import Std

/-! Specification for finite binary evidence. The report checker instantiates
    these definitions on the actual rows, independent of Rust's bit masks. -/
namespace Analysis

abbrev Term := List Nat  -- 0 wildcard, 1 observed zero, 2 observed one
abbrev Rule := List Term

structure Row where
  id : Nat
  x : List Nat  -- 0 observed zero, 1 observed one, 2 unknown, 3 outside
  y : Nat
  deriving DecidableEq, Repr

def eligible (r : Row) : Bool := (r.y :: r.x).all (· < 3)
def observed (r : Row) : Bool := (r.y :: r.x).all (· < 2)
def accepts (t : Term) (xs : List Nat) : Bool :=
  t.length == xs.length && (t.zip xs).all fun (v,x) => v == 0 || v == x+1
def matchesRule (rule : Rule) (r : Row) : Bool := rule.any (accepts · r.x)

def scored (rs : List Row) := rs.filter observed
def matched (rs : List Row) (rule : Rule) := (scored rs).filter (matchesRule rule)
def positive (rs : List Row) := rs.filter (·.y == 1)
def counts (rs : List Row) (rule : Rule) : Nat × Nat :=
  let ms := matched rs rule
  ((positive ms).length, ms.length)
def passes (p q k : Nat) (c : Nat × Nat) : Bool := k ≤ c.2 && c.2 * p ≤ c.1 * q

theorem observed_implies_eligible (r : Row) (h : observed r = true) : eligible r = true := by
  simp only [observed, eligible, List.all_eq_true, decide_eq_true_eq] at *
  exact fun v hv => Nat.lt_trans (h v hv) (by decide)

theorem covers_iff (rs : List Row) (r : Row) (t : Rule) :
    r ∈ matched rs t ↔ r ∈ rs ∧ observed r = true ∧ matchesRule t r = true := by
  simp [matched, scored, and_comm]

theorem reported_instances_applicable {r : Row} {rs : List Row} {t : Rule}
    (h : r ∈ matched rs t) : eligible r = true :=
  observed_implies_eligible r ((covers_iff rs r t).mp h).2.1

theorem counts_bounded (rs : List Row) (t : Rule) : (counts rs t).1 ≤ (counts rs t).2 :=
  List.length_filter_le _ _

theorem excluded_irrelevant (rs ss : List Row) (t : Rule)
    (h : scored rs = scored ss) : counts rs t = counts ss t := by
  simp [counts, matched, h]

def words (alphabet : List Nat) : Nat → List Term
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (words alphabet n).map (a :: ·)

theorem words_iff (alphabet : List Nat) (n : Nat) (t : Term) :
    t ∈ words alphabet n ↔ t.length = n ∧ ∀ x ∈ t, x ∈ alphabet := by
  induction n generalizing t with
  | zero => cases t <;> simp [words]
  | succ n ih =>
    cases t with
    | nil => simp [words]
    | cons a t => simp [words, ih]; grind

def proper (g t : Term) : Bool :=
  g != t && g.length == t.length && (g.zip t).all fun (x,y) => x == 0 || x == y

def minimal (candidates : Rule) (pass : Term → Bool) : Rule :=
  candidates.filter fun t => pass t && !(candidates.any fun g => proper g t && pass g)

theorem minimal_iff (candidates : Rule) (pass : Term → Bool) (t : Term) :
    t ∈ minimal candidates pass ↔
      t ∈ candidates ∧ pass t = true ∧
        ∀ g ∈ candidates, proper g t = true → pass g = false := by
  simp [minimal]

def subsets : Rule → List Rule
  | [] => [[]]
  | t::ts => let rest := subsets ts; rest ++ rest.map (t :: ·)

theorem subsets_iff (ts xs : Rule) : xs ∈ subsets ts ↔ xs.Sublist ts := by
  induction ts generalizing xs with
  | nil => simp [subsets]
  | cons t ts ih =>
    simp only [subsets,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (h | ⟨ys,h,rfl⟩)
      · exact h.cons t
      · exact h.cons_cons t
    · intro h
      cases h with
      | cons _ h => exact Or.inl h
      | cons_cons _ h => exact Or.inr ⟨_,h,rfl⟩

def literals (ts : Rule) := (ts.flatten.filter (· != 0)).length
def cheaper (s t : Rule) : Bool :=
  if s.length != t.length then decide (s.length < t.length)
  else if literals s != literals t then decide (literals s < literals t)
  else decide (s < t)

/-- Inspect one branch at a time. Once the chosen prefix has more terms
    than the proposed answer, no extension can improve on it. -/
def unbeaten (covers : Rule → Bool) (answer : Rule) : Rule → Rule → Bool
  | [], chosen => !(cheaper chosen answer && covers chosen)
  | t::ts, chosen =>
    if answer.length < chosen.length then true
    else unbeaten covers answer ts chosen && unbeaten covers answer ts (chosen ++ [t])

theorem unbeaten_iff (covers : Rule → Bool) (answer primes chosen : Rule) :
    unbeaten covers answer primes chosen = true ↔
      ∀ xs, xs.Sublist primes → covers (chosen ++ xs) = true →
        cheaper (chosen ++ xs) answer = false := by
  induction primes generalizing chosen with
  | nil => simp [unbeaten]; grind
  | cons t ts ih =>
    rw [unbeaten]
    split
    · rename_i big
      refine iff_of_true rfl (fun xs _ _ => ?_)
      have lt : answer.length < (chosen ++ xs).length := by simp; omega
      unfold cheaper
      rw [ite_eq_left (show ((chosen ++ xs).length != answer.length) = true by simp only [bne_iff_ne]; omega)]
      simp only [decide_eq_false_iff_not]; omega
    · rw [Bool.and_eq_true,ih,ih]
      constructor
      · rintro ⟨skip,take⟩ xs sub
        rcases List.sublist_cons_iff.mp sub with no | ⟨ys,rfl,yes⟩
        · exact skip xs no
        · simpa using take ys yes
      · intro all
        exact ⟨fun xs h => all xs (h.cons t),
          fun xs h => by simpa using all (t::xs) (h.cons_cons t)⟩

def optimal (primes result : Rule) (covers : Rule → Bool) :=
  result.isSublist primes && covers result && unbeaten covers result primes []

theorem optimal_iff (primes result : Rule) (covers : Rule → Bool) :
    optimal primes result covers = true ↔
    result.Sublist primes ∧ covers result = true ∧
      ∀ x, x.Sublist primes → covers x = true → cheaper x result = false := by
  simp [optimal,unbeaten_iff,and_assoc,List.isSublist_iff_sublist]

/-- Members of a sorted prime list retain its order. Fewer terms take
    precedence over fewer literals and then lexicographic order. -/
theorem optimal_cost {primes answer : Rule} {covers : Rule → Bool}
    (checked : optimal primes answer covers = true) (other : Rule)
    (sub : other.Sublist primes) (feasible : covers other = true) :
    answer.length ≤ other.length ∧
    (answer.length = other.length → literals answer ≤ literals other) ∧
    (answer.length = other.length → literals answer = literals other → ¬ other < answer) := by
  have best := (optimal_iff _ _ _).mp checked |>.2.2 other sub feasible
  simp only [cheaper,bne_iff_ne,ne_eq] at best
  split at best
  · simp only [decide_eq_false_iff_not] at best; omega
  · split at best
    · simp only [decide_eq_false_iff_not] at best; omega
    · simp only [decide_eq_false_iff_not] at best; exact ⟨by omega,by omega,fun _ _ => best⟩

def configurations (k : Nat) := words [0,1] k
def labels (rs : List Row) (k p q minSupport : Nat) :=
  (configurations k).map fun bits => passes p q minSupport (counts rs [bits.map (·+1)])

def tablePrimes (k : Nat) (ys : List Bool) :=
  minimal (words [0,1,2] k) fun t =>
    ((configurations k).zip ys).all fun (bits,y) => !accepts t bits || y

def coversTable (k : Nat) (ys : List Bool) (ts : Rule) :=
  (configurations k).map (fun bits => ts.any (accepts · bits)) == ys

/- A completed case contributes a failure, a nonmatch or a success. Their
   margins are ordered for every legal cutoff, including zero and one. -/
inductive Contribution where
  | no | skip | yes
  deriving DecidableEq, Repr
open Contribution

def margin (p q : Nat) : Contribution → Int
  | no => -(p : Int)
  | skip => 0
  | yes => (q : Int) - p

def total (p q : Nat) (w : List Contribution) : Int := (w.map (margin p q)).sum
abbrev Choices := List (List Contribution)
inductive feasible : Choices → List Contribution → Prop where
  | nil : feasible [] []
  | cons {d : List Contribution} {c : Contribution} {ds : Choices} {cs : List Contribution} :
      c ∈ d → feasible ds cs → feasible (d::ds) (c::cs)

def low (d : List Contribution) := if no ∈ d then no else if skip ∈ d then skip else yes
def high (d : List Contribution) := if yes ∈ d then yes else if skip ∈ d then skip else no

theorem attained (xs : Choices) (hne : ∀ d ∈ xs, d ≠ []) :
    feasible xs (xs.map low) ∧ feasible xs (xs.map high) := by
  induction xs with
  | nil => exact ⟨.nil,.nil⟩
  | cons d xs ih =>
    have ne := hne d (by simp)
    obtain ⟨hl,hh⟩ := ih (fun x hx => hne x (by simp [hx]))
    have ex : ∃ c, c ∈ d := by cases d <;> simp_all
    obtain ⟨c,hc⟩ := ex
    constructor
    · refine feasible.cons ?_ hl
      unfold low; grind [cases Contribution]
    · refine feasible.cons ?_ hh
      unfold high; grind [cases Contribution]

theorem sharp {p q : Nat} (hp : p ≤ q) {xs : Choices} {w : List Contribution}
    (h : feasible xs w) :
    total p q (xs.map low) ≤ total p q w ∧ total p q w ≤ total p q (xs.map high) := by
  induction h with
  | nil => simp [total]
  | @cons d c ds cs hc _ ih =>
    have a : margin p q (low d) ≤ margin p q c := by
      unfold low; grind [cases Contribution,margin]
    have b : margin p q c ≤ margin p q (high d) := by
      unfold high; grind [cases Contribution,margin]
    simp only [List.map_cons,total,List.sum_cons] at *
    omega


def Good (rule : Rule) (r : Row) : Prop :=
  observed r = true ∧ (matchesRule rule r = true → r.y = 1)

def Valid (rs : List Row) (rule : Rule) (k : Nat) : Prop :=
  0 < k ∧ k ≤ (matched rs rule).length ∧ ∀ r ∈ rs, Good rule r

structure Certified (rs : List Row) (rule : Rule) (k : Nat) : Prop where
  valid : Valid rs rule k

theorem extend_iff_new_cases {rs : List Row} {rule : Rule} {k : Nat}
    (c : Certified rs rule k) (added : List Row) :
    Valid (rs ++ added) rule k ↔ ∀ r ∈ added, Good rule r := by
  obtain ⟨pos,support,good⟩ := c.valid
  have enough : k ≤ (matched (rs ++ added) rule).length := by
    simp [matched, scored,List.filter_append] at support ⊢
    omega
  simp [Valid,pos,enough]; grind

def inus (rs : List Row) (t alone erased : Term) (k : Nat) : Prop :=
  Valid rs [t] k ∧
  (∃ r ∈ rs, accepts alone r.x = true ∧ r.y = 0) ∧
  (∃ r ∈ rs, accepts erased r.x = true ∧ r.y = 0) ∧
  (∃ r ∈ rs, accepts t r.x = false ∧ r.y = 1)

def certify (rs : List Row) (t alone erased : Term) (k : Nat) : Bool :=
  k > 0 && k ≤ (matched rs [t]).length &&
  rs.all (fun r => observed r && (!accepts t r.x || r.y == 1)) &&
  rs.any (fun r => accepts alone r.x && r.y == 0) &&
  rs.any (fun r => accepts erased r.x && r.y == 0) &&
  rs.any (fun r => !accepts t r.x && r.y == 1)

theorem certify_iff (rs : List Row) (t alone erased : Term) (k : Nat) :
    certify rs t alone erased k = true ↔ inus rs t alone erased k := by
  simp [certify,inus,Valid,Good,matchesRule,and_assoc]
  grind

def localRows : List Row :=
  [⟨1,[1,1],1⟩,⟨2,[1,0],0⟩,⟨3,[0,1],0⟩,⟨4,[0,0],1⟩]
def crosses (rs : List Row) := certify rs [2,2] [2,0] [0,2] 1

theorem local_data_insufficient :
    crosses localRows = true ∧
    crosses (localRows ++ [⟨5,[1,1],1⟩]) = true ∧
    crosses (localRows ++ [⟨5,[1,1],0⟩]) = false := by decide +kernel

theorem restriction_loses_witnesses :
    crosses [⟨1,[1,1],1⟩] = false := by decide +kernel

def consistencyCounts (w : List Contribution) : Nat × Nat :=
  ((w.filter (· == yes)).length, (w.filter (· != skip)).length)

theorem margin_identity (p q : Nat) (w : List Contribution) :
    total p q w =
      (consistencyCounts w).1 * (q : Int) - (consistencyCounts w).2 * (p : Int) := by
  induction w with
  | nil => simp [total, consistencyCounts]
  | cons c cs ih =>
    cases c <;> simp [total, consistencyCounts, margin, Int.add_mul] at * <;> omega

theorem margin_iff (p q : Nat) (w : List Contribution) :
    0 ≤ total p q w ↔ (consistencyCounts w).2 * p ≤ (consistencyCounts w).1 * q := by
  rw [margin_identity]
  simp [Int.sub_nonneg, ← Int.natCast_mul]

def fillBits : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (if x == 2 then [0,1] else [x]).flatMap fun v => (fillBits xs).map (v :: ·)

def alternatives (r : Row) (rule : Rule) : List Contribution :=
  (fillBits r.x).flatMap fun xs =>
    if rule.any (accepts · xs) then
      if r.y == 2 then [no,yes] else if r.y == 1 then [yes] else [no]
    else [skip]

def supportRange (xs : Choices) : Nat × Nat :=
  ((xs.filter (fun d => !(d.contains skip))).length,
   (xs.filter (fun d => d.any (· != skip))).length)

theorem support_bounds {xs : Choices} {w : List Contribution} (h : feasible xs w) :
    (supportRange xs).1 ≤ (consistencyCounts w).2 ∧
      (consistencyCounts w).2 ≤ (supportRange xs).2 := by
  induction h with
  | nil => simp [supportRange,consistencyCounts]
  | @cons d c ds cs hc _ ih =>
    have hne : c ≠ skip → (d.any (· != skip)) = true := by
      intro h; exact List.any_eq_true.mpr ⟨c,hc,by simpa using h⟩
    simp only [supportRange,consistencyCounts,List.filter_cons] at *
    cases c <;> simp_all <;> split <;> (try simp_all) <;> omega


def endpoint (xs : Choices) (pick : List Contribution → Contribution) :=
  consistencyCounts (xs.map pick)

def verdict (xs : Choices) (p q k : Nat) : Nat :=
  let (l,h) := supportRange xs
  if h < k then 1 else if l < k then 2 else
  if passes p q k (endpoint xs low) then 3
  else if passes p q k (endpoint xs high) then 5 else 4

def compute (rs : List Row) (ts : Rule) (p q k : Nat) :=
  let c := counts rs ts
  (c,(positive (scored rs)).length,if c.2 < k then none else some (passes p q k c))

def fillMatches (rs fs : List Row) : Bool :=
  rs.length == fs.length && (rs.zip fs).all fun (r,f) =>
    r.id == f.id && observed f && (r.y == 2 || r.y == f.y) &&
    r.x.length == f.x.length &&
    (r.x.zip f.x).all fun (x,y) => x == 2 || x == y

def table (rs : List Row) (k : Nat) :=
  (configurations k).map fun bits => counts rs [bits.map (·+1)]

/-- Check the field, prime set and chosen optimum as distinct properties. -/
def checkFit (rs : List Row) (n p q k : Nat) (cs : List (Nat × Nat))
    (ys : List Bool) (primes result : Rule) : Bool :=
  table rs n == cs && cs.all (fun c => c.2 ≥ k) &&
  labels rs n p q k == ys && tablePrimes n ys == primes &&
  optimal primes result (coversTable n ys)

/-- Entire fuzzy calculation on scaled integer memberships. -/
def fuzzyTerm (scale : Nat) (word : Term) (xs : List Nat) : Nat :=
  (word.zip xs).foldl (fun acc (d,x) =>
    min acc (if d == 0 then scale else if d == 1 then scale - x else x)) scale

def fuzzyTotals (rs : List (List Nat × Nat × Nat)) (terms : Rule) (weighted : Bool) :=
  rs.foldl (fun (n,d,v,s) (xs,y,w) =>
    let w := if weighted then w else 1000000
    let x := (terms.map (fuzzyTerm 1000000 · xs)).foldl max 0
    (n+w*min x y, d+w*x, v+w*y, s + if w*x > 0 then 1 else 0)) (0,0,0,0)

def sameRatio (n d : Nat) (r : Option (Nat × Nat)) : Bool :=
  match r with
  | none => d == 0
  | some (a,b) => d > 0 && b > 0 && n*b == a*d

def checkFuzzy (rs : List (List Nat × Nat × Nat)) (terms : Rule)
    (weighted : Bool) (p q k : Nat) (support : Nat)
    (cons cov : Option (Nat × Nat)) (pass : Option Bool) : Bool :=
  let (n,d,v,s) := fuzzyTotals rs terms weighted
  sameRatio n d cons && sameRatio n v cov && s == support &&
  pass == (if s < k then none else some (decide (p*d ≤ q*n)))


def fuzzyPass (rows : List (List Nat × Nat × Nat)) (p q k : Nat) (t : Term) :=
  let (n,d,_,s) := fuzzyTotals rows [t] true
  k ≤ s && p*d ≤ q*n

def sameTerms (a b : Rule) : Bool :=
  a.length == b.length && a.all b.contains && b.all a.contains

structure MultiRow where
  id : Nat
  possible : List (List Nat)
  domains : List (Option (List Nat))
  y : Nat

def projectValue (included : List Nat) (possible : List Nat) (domain : Option (List Nat)) : Nat :=
  match domain with
  | none => 3
  | some levels =>
    if !(included.all levels.contains) then 3
    else if included.isEmpty then (if possible.length > 1 then 2 else 1)
    else if possible.all included.contains then 1
    else if possible.any included.contains then 2 else 0

def recode (rs : List MultiRow) (sets : List (List Nat)) :=
  rs.map fun r => Row.mk r.id
    ((sets.zip (r.possible.zip r.domains)).map fun (s,(x,d)) => projectValue s x d) r.y

def project (rs : List MultiRow) (t : Term) :=
  recode rs (t.map fun v => if v == 0 then [] else [v])

def multiWords : List Nat → Rule
  | [] => [[]]
  | k::ks => (List.range (k+1)).flatMap fun l => (multiWords ks).map (l :: ·)

def multiRule (t : Term) : Rule := [t.map (fun x => if x == 0 then 0 else 2)]
def multiPass (rs : List MultiRow) (p q k : Nat) (whole : Bool) (t : Term) :=
  let rows := project rs t
  (!whole || rows.all eligible) && passes p q k (counts rows (multiRule t))

def signature (r : Row) : List Bool := (r.x ++ [r.y]).map (· != 3)

theorem signature_field (r : Row) (h : ∀ v ∈ r.y :: r.x, v ≤ 3) :
    eligible r = true ↔ (signature r).all id = true := by
  simp [eligible,signature,List.all_eq_true] at *
  grind

theorem block_unique (rs : List Row) (s t : List Bool) (r : Row)
    (hs : r ∈ rs.filter (fun x => signature x == s))
    (ht : r ∈ rs.filter (fun x => signature x == t)) : s = t := by
  simp at hs ht
  exact hs.2.symm.trans ht.2

theorem block_complete (rs : List Row) (r : Row) (hr : r ∈ rs) :
    r ∈ rs.filter (fun x => signature x == signature r) := by simp [hr]


def finding (rule : Rule) (p q k : Nat) (whole : Bool) (rs : List Row) : Nat :=
  if whole && !(rs.all eligible) then 0
  else verdict ((rs.filter eligible).map (alternatives · rule)) p q k

abbrev Cell := Nat × Nat

def questions (rs : List Row) : List Cell :=
  (rs.filter eligible).flatMap fun r =>
    ((r.x ++ [r.y]).zipIdx.filter (fun pair => pair.1 == 2)).map (fun pair => (r.id,pair.2))

def answer (rs : List Row) (cell : Cell) (v : Nat) :=
  rs.map fun r => if r.id != cell.1 then r
    else if cell.2 == r.x.length then { r with y := v }
    else { r with x := r.x.set cell.2 v }

def resolved (c : Nat) : Bool := c != 2 && c != 5

/-- Feasibility at a given depth. Both replies must lead to a solution. -/
def within (evaluate : List Row → Nat) : Nat → List Row → Bool
  | 0, rs => resolved (evaluate rs)
  | n+1, rs => resolved (evaluate rs) || (questions rs).any fun cell =>
      within evaluate n (answer rs cell 0) && within evaluate n (answer rs cell 1)

inductive Solvable (evaluate : List Row → Nat) : Nat → List Row → Prop where
  | done {rs n} : resolved (evaluate rs) = true → Solvable evaluate n rs
  | branch {rs n cell} : cell ∈ questions rs →
      Solvable evaluate n (answer rs cell 0) → Solvable evaluate n (answer rs cell 1) →
      Solvable evaluate (n+1) rs

theorem within_iff (evaluate : List Row → Nat) (n : Nat) (rs : List Row) :
    within evaluate n rs = true ↔ Solvable evaluate n rs := by
  induction n generalizing rs with
  | zero =>
    rw [within]
    constructor
    · exact Solvable.done
    · intro h; cases h with | done h => exact h
  | succ n ih =>
    simp only [within,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,ih]
    constructor
    · rintro (h | ⟨cell,h,a,b⟩)
      · exact .done h
      · exact .branch h a b
    · intro h
      cases h with
      | done h => exact Or.inl h
      | branch h a b => exact Or.inr ⟨_,h,a,b⟩

theorem can_delay {ev : List Row → Nat} {n : Nat} {rs : List Row}
    (h : Solvable ev n rs) : ∀ m ≥ n, Solvable ev m rs := by
  induction h with
  | done h => exact fun _ _ => .done h
  | branch member _ _ left right =>
    intro m hm
    cases m with
    | zero => omega
    | succ k => exact .branch member (left k (by omega)) (right k (by omega))

theorem minimum_questions (ev : List Row → Nat) (n : Nat) (rs : List Row)
    (yes : within ev n rs = true)
    (no : n > 0 → within ev (n-1) rs = false) :
    Solvable ev n rs ∧ ∀ m < n, ¬ Solvable ev m rs := by
  refine ⟨(within_iff ..).mp yes, ?_⟩
  intro m hm h
  have reached := (within_iff ev (n-1) rs).mpr (can_delay h _ (by omega))
  rw [no (by omega)] at reached
  contradiction

end Analysis
