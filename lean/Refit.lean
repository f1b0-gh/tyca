import Std

/-!
Run with lean +leanprover/lean4:v4.37.1 lean/Refit.lean.

A fixed, supported binary table. The release gives the cell sizes and
success counts after omitting each condition in turn. Counts are integers
so differences never truncate. Bounds and row labels are handled separately.
-/
namespace Refit

def Cube : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

def pivot : (n : Nat) → Cube n
  | 0 => ()
  | n + 1 => (true, pivot n)

def up : (n : Nat) → Cube n → Bool
  | 0, _ => true
  | n+1, (b, i) => if b then up n i else !(up n i)

theorem root_up (n : Nat) : up n (pivot n) = true := by
  induction n with
  | zero => rfl
  | succ _ e => simpa [up, pivot] using e

/-- All totals after summing out any one coordinate agree. For n+1
    compare the first axis and then the others in the two slices. -/
def Same : (n : Nat) → (Cube n → Int) → (Cube n → Int) → Prop
  | 0, _, _ => True
  | n+1, f, g =>
      (∀ i, f (false, i) + f (true, i) = g (false, i) + g (true, i)) ∧
      ∀ b, Same n (fun i => f (b, i)) (fun i => g (b, i))

theorem margins_iff (n : Nat) (f g : Cube n → Int) :
    Same n f g ↔ ∀ i, g i - f i =
      if up n i then g (pivot n) - f (pivot n) else f (pivot n) - g (pivot n) := by
  induction n with
  | zero =>
    simp only [Same]
    exact ⟨fun _ i => by cases i; rfl, fun _ => trivial⟩
  | succ n ih =>
    simp only [Same, ih, pivot]
    constructor
    · rintro ⟨ax, slice⟩ ⟨b,i⟩
      have root := ax (pivot n)
      have h := slice b i
      cases b <;> cases u : up n i <;> simp [up, u] at h ⊢ <;> omega
    · intro h
      constructor
      · intro i
        have l := h (false,i)
        have r := h (true,i)
        cases u : up n i <;> simp [up, u] at l r <;> omega
      · intro b i
        have k := h (b,i)
        have r := h (b,pivot n)
        cases b <;> cases u : up n i <;> simp [up, root_up, u] at k r ⊢ <;> omega

/-- After centring at the unknown pivot, each count is base + z or base - z. -/
def atCount (base : Int) (rising : Bool) (z : Int) : Int :=
  if rising then base + z else base - z

/-- The signed base table need not itself be physically possible. -/
theorem parameterisation (n : Nat) (base g : Cube n → Int)
    (zero : base (pivot n) = 0) :
    Same n base g ↔ ∃ z, ∀ i, g i = atCount (base i) (up n i) z := by
  rw [margins_iff]
  constructor
  · intro h
    refine ⟨g (pivot n), fun i => ?_⟩
    have a := h i
    cases u : up n i <;> simp [zero, u, atCount] at a ⊢ <;> omega
  · rintro ⟨z, h⟩ i
    rw [h i, h (pivot n), zero, root_up]
    cases u : up n i <;> simp [atCount] <;> omega

/-- Every unresolved difference in tables must change every cell.
    In an extension with the old outcomes fixed this requires at least
    one unresolved outcome in each cell. -/
theorem one_cell_suffices {n : Nat} {f g : Cube n → Int}
    (same : Same n f g) (i : Cube n) (eq : f i = g i) : f = g := by
  have h := (margins_iff n f g).mp same
  have e := h i
  have root : f (pivot n) = g (pivot n) := by
    cases u : up n i <;> simp [u] at e <;> omega
  funext j
  have t := h j
  rw [root] at t
  simp at t
  omega

/-- Adding one observation to each cell can flip just the designated
    positive row. The three initial rows stand for three kinds of cells. -/
theorem sharp_extension (y : Int) (binary : y = 0 ∨ y = 1) :
    3*4 ≤ 4*3 ∧ (3*5 ≤ 4*(3+y) ↔ y = 1) ∧
    3*4 ≤ 4*(3+y) ∧ ¬ 3*4 ≤ 4*y := by omega

/-- A row may carry tighter bounds from confirmed observations. The target
    is a fixed Boolean function, evaluated against an inclusive threshold. -/
structure Row where
  base : Int
  rising : Bool
  low : Int
  high : Int
  threshold : Int
  target : Bool
  deriving Repr

def admissible (r : Row) (z : Int) : Prop :=
  r.low ≤ atCount r.base r.rising z ∧ atCount r.base r.rising z ≤ r.high

def hit (r : Row) (z : Int) : Prop :=
  r.threshold ≤ atCount r.base r.rising z

theorem inclusive_three_quarters (p n : Int) :
    (3*n + 3) / 4 ≤ p ↔ 3*n ≤ 4*p := by omega

def fits (r : Row) (z : Int) : Prop := hit r z ↔ r.target = true

/-- Use the rows where the rule under review is true. This is its
    consistency numerator. Its denominator is fixed by the cell sizes. -/
def positives (rs : List Row) (z : Int) : Int :=
  (rs.map fun r => atCount r.base r.rising z).sum

def imbalance (rs : List Row) : Int :=
  (rs.map fun r => if r.rising then (1 : Int) else -1).sum

theorem aggregate (rs : List Row) (z : Int) :
    positives rs z = positives rs 0 + imbalance rs * z := by
  induction rs with
  | nil => simp [positives, imbalance]
  | cons r rs ih =>
    unfold positives imbalance at *
    simp only [List.map_cons, List.sum_cons, Int.add_mul, ih]
    cases r.rising <;> simp [atCount] <;> omega

theorem informative_iff (rs : List Row) (x y : Int) (ne : x ≠ y) :
    positives rs x ≠ positives rs y ↔ imbalance rs ≠ 0 := by
  rw [aggregate rs x, aggregate rs y]
  exact ⟨fun h z => h (by rw [z]; simp), fun h eq => ne (Int.eq_of_mul_eq_mul_left h (Int.add_left_cancel eq))⟩

/-- First integer on the new side of this row's cutoff. -/
def split (r : Row) : Int :=
  if r.rising then r.threshold - r.base else r.base - r.threshold + 1

theorem hit_iff (r : Row) (z : Int) :
    hit r z ↔ if r.rising then split r ≤ z else z < split r := by
  unfold hit atCount split
  cases r.rising <;> simp <;> omega

theorem same_labels (rs : List Row) {x y : Int} (h : x ≤ y) :
    (∀ r ∈ rs, hit r x ↔ hit r y) ↔ ¬ ∃ r ∈ rs, x < split r ∧ split r ≤ y := by
  simp only [hit_iff, not_exists, not_and]
  constructor
  · intro agree r hr
    have e := agree r hr
    cases a : r.rising <;> simp [a] at e ⊢ <;> omega
  · intro none r hr
    have e : ¬ (x < split r ∧ split r ≤ y) := fun hxy => none r hr hxy.1 hxy.2
    cases r.rising <;> simp <;> omega

def lower (r : Row) : Int :=
  if r.rising then r.low - r.base else r.base - r.high

def upper (r : Row) : Int :=
  if r.rising then r.high - r.base else r.base - r.low

def restrictRow (r : Row) (test : Bool) : Int × Int :=
  if !test then (lower r, upper r)
  else if r.rising == r.target then (max (lower r) (split r), upper r)
  else (lower r, min (upper r) (split r - 1))

theorem row_iff (r : Row) (test : Bool) (z : Int) :
    (admissible r z ∧ (test = true → fits r z)) ↔
      (restrictRow r test).1 ≤ z ∧ z ≤ (restrictRow r test).2 := by
  rcases r with ⟨b, s, l, u, t, a⟩
  cases test <;> cases s <;> cases a <;>
    simp [admissible, fits, hit, atCount, restrictRow, lower, upper, split, Int.max_le,
          Int.le_min] <;> omega

def interval : List Row → Bool → (Int × Int) → (Int × Int)
  | [], _, bounds => bounds
  | r :: rs, test, bounds =>
    let t := interval rs test bounds
    let h := restrictRow r test
    (max t.1 h.1, min t.2 h.2)

theorem exact_interval (rs : List Row) (test : Bool) (bounds : Int × Int) (z : Int) :
    ((bounds.1 ≤ z ∧ z ≤ bounds.2) ∧
      ∀ r ∈ rs, admissible r z ∧ (test = true → fits r z)) ↔
    (interval rs test bounds).1 ≤ z ∧ z ≤ (interval rs test bounds).2 := by
  induction rs with
  | nil => simp [interval]
  | cons r rs ih =>
    simp only [interval, List.forall_mem_cons, Int.max_le, Int.le_min]
    rw [row_iff r]
    grind

/- The target interval is nonempty and contained in [l,h].
   A question returns one comparison with a threshold. A decoder
   can use either polarity, or ignore the bit. -/
def OneCut (l h a b : Int) : Prop :=
  ∃ (c : Int) (infer : Bool → Prop), ∀ z, l ≤ z → z ≤ h →
    (infer (decide (c ≤ z)) ↔ a ≤ z ∧ z ≤ b)

theorem zero_iff {l h a b : Int} (la : l ≤ a) (ab : a ≤ b) (bh : b ≤ h) :
    (∃ d : Prop, ∀ z, l ≤ z → z ≤ h → (d ↔ a ≤ z ∧ z ≤ b)) ↔
      a = l ∧ b = h := by
  constructor
  · rintro ⟨d, yes⟩
    have mid := (yes a la (by omega)).mpr ⟨Int.le_refl _, ab⟩
    have left := (yes l (by omega) (by omega)).mp mid
    have right := (yes h (by omega) (by omega)).mp mid
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨True, fun _ x y => iff_of_true trivial ⟨x, y⟩⟩

theorem one_iff {l h a b : Int} (la : l ≤ a) (ab : a ≤ b) (bh : b ≤ h) :
    OneCut l h a b ↔ a = l ∨ b = h := by
  constructor
  · rintro ⟨c, infer, yes⟩
    have mid := (yes a la (by omega)).mpr ⟨Int.le_refl _, ab⟩
    by_cases small : c ≤ a
    · have eq : decide (c ≤ a) = decide (c ≤ h) := by simp [small, show c ≤ h by omega]
      rw [eq] at mid
      have right := (yes h (by omega) (by omega)).mp mid
      omega
    · have eq : decide (c ≤ a) = decide (c ≤ l) := by simp [small, show ¬ c ≤ l by omega]
      rw [eq] at mid
      have left := (yes l (by omega) (by omega)).mp mid
      omega
  · rintro (rfl | rfl)
    · refine ⟨b + 1, fun t => t = false, ?_⟩
      intro z zl zh
      simp
      omega
    · refine ⟨a, fun t => t = true, ?_⟩
      intro z zl zh
      simp
      omega

theorem two_cuts (a b z : Int) :
    (decide (a ≤ z) = true ∧ decide (b + 1 ≤ z) = false) ↔ a ≤ z ∧ z ≤ b := by
  simp
  omega

/-- In the construction with m rows of size 4m, assign a distinct rank
    j in 1,...,m to each row. Over the common shift u in [0,m] each
    count stays feasible and changes label at exactly its assigned rank. -/
theorem ranked_switch (m j u : Int) (s : Bool)
    (rank : 1 ≤ j ∧ j ≤ m) (window : 0 ≤ u ∧ u ≤ m) :
    let p := atCount (if s then 3*m-j else 3*m+j-1) s u
    (0 ≤ p ∧ p ≤ 4*m) ∧ (3*m ≤ p ↔ if s then j ≤ u else u < j) := by
  cases s <;> simp [atCount] <;> omega

#print axioms margins_iff
#print axioms parameterisation
#print axioms one_cell_suffices
#print axioms sharp_extension
#print axioms inclusive_three_quarters
#print axioms informative_iff
#print axioms same_labels
#print axioms exact_interval
#print axioms zero_iff
#print axioms one_iff
#print axioms two_cuts
#print axioms ranked_switch
end Refit
