import Evidence
import Projection

/-! Specification of the compact rule/outcome stream. Each case contributes
    a ternary rule membership and a ternary outcome in row-major order. The
    case position is its ID. Code 9 means the question is undefined for the
    requested population. Bytes above 9 are malformed, even after a 9. -/
namespace Wire
open Analysis Contribution

def flag (kind b : Nat) : Bool :=
  match kind with
  | 0 => decide (9 < b)
  | 1 => b == 9
  | 2 => decide (3 ≤ b ∧ b ≤ 5)
  | 3 => decide (3 ≤ b ∧ b ≤ 8)
  | 4 => b == 4
  | 5 => decide (3 ≤ b ∧ b ≤ 6) || b == 8
  | 6 => b == 4 || b == 5 || b == 7 || b == 8
  | _ => decide (3 ≤ b ∧ b ≤ 5) || b == 7 || b == 8

def number (bs : List Nat) (kind : Nat) := (bs.filter (flag kind)).length

theorem valid (bs : List Nat) :
    number bs 0 = 0 ↔ ∀ b ∈ bs, b ≤ 9 := by
  simp [number,List.filter_eq_nil_iff,flag]

theorem present (bs : List Nat) :
    number bs 1 = 0 ↔ 9 ∉ bs := by
  simp [number,List.filter_eq_nil_iff,flag]
  grind

theorem eligible_rows {bs : List Nat} (h : ∀ b ∈ bs, b < 9) (i : Nat) :
    ∀ r ∈ rows bs i, eligible r = true := by
  induction bs generalizing i with
  | nil => simp [rows]
  | cons b bs ih =>
    have hb := h b (by simp)
    have rest := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) (i+1)
    rw [rows]
    exact List.forall_mem_cons.mpr ⟨by simp [eligible,row]; omega, rest⟩

def corresponds (d : List Contribution) (b : Nat) : Prop :=
  flag 2 b = !(d.contains skip) ∧
  flag 3 b = d.any (· != skip) ∧
  flag 4 b = (low d == yes) ∧ flag 5 b = (low d != skip) ∧
  flag 6 b = (high d == yes) ∧ flag 7 b = (high d != skip)

theorem one (b i : Nat) (h : b < 9) :
    corresponds (alternatives (row i b) rule) b := by
  have cases9 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
      b = 6 ∨ b = 7 ∨ b = 8 := by omega
  rcases cases9 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    change corresponds (alternatives (row 0 _) rule) _ <;>
    unfold corresponds <;> decide

theorem counts_exact {bs : List Nat} (h : ∀ b ∈ bs, b < 9) (i : Nat) :
    let ds := choices (rows bs i) rule
    supportRange ds = (number bs 2, number bs 3) ∧
    endpoint ds low = (number bs 4, number bs 5) ∧
    endpoint ds high = (number bs 6, number bs 7) := by
  induction bs generalizing i with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨h2,h3,h4,h5,h6,h7⟩ := one b i (h b (by simp))
    have step := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) (i+1)
    simp only [rows,choices, List.map_cons,supportRange,endpoint,consistencyCounts,
      number,Prod.mk.injEq,List.filter_cons,h2,h3,h4,h5,h6,h7] at step ⊢
    obtain ⟨⟨a,b'⟩,⟨c,d⟩,e,f⟩ := step
    constructor
    · constructor <;> split <;> simp_all
    · constructor <;> constructor <;> split <;> simp_all

/-- This predicate refers only to the compatible datasets, the scoring rule,
    and their quantifiers. Neither a tally nor an endpoint is part of the input. -/
def JustifiedFor (rs : List Row) (rule : Rule) (p q k code : Nat) : Prop :=
  let below := fun fs => (counts fs rule).2 < k
  let claim := binaryClaim rs rule p q k
  (code = 1 ↔ ∀ fs, Compatible rs fs → below fs) ∧
  (code = 2 ↔ (∃ fs, Compatible rs fs ∧ below fs) ∧
              (∃ fs, Compatible rs fs ∧ k ≤ (counts fs rule).2)) ∧
  ((∀ fs, Compatible rs fs → k ≤ (counts fs rule).2) →
    (code = 3 ↔ DTYCA.Warrants claim .proved) ∧
    (code = 4 ↔ DTYCA.Warrants claim .refuted) ∧
    (code = 5 ↔ DTYCA.Warrants claim .underdetermined))

abbrev Justified (rs : List Row) := JustifiedFor rs rule

def Response (bs : List Nat) (p q k code : Nat) : Prop :=
  if p > q ∨ q = 0 ∨ k = 0 ∨ ¬ (∀ b ∈ bs, b ≤ 9) then code = 255
  else if 9 ∈ bs then code = 0
  else Justified (rows bs 0) p q k code

def Accepts (bytes : List Nat) (code : Nat) : Prop :=
  match bytes with
  | p :: q :: k :: bs => Response bs p q k code
  | _ => code = 255

end Wire

namespace Wire
open Analysis

/-- Two projections have exactly the same attainable integer count pairs. -/
theorem projection_exact {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    {t : Rule} {bs : List Nat} (ok : projects rs t bs = true) (c : Nat × Nat) :
    (∃ fs, Compatible rs fs ∧ counts fs t = c) ↔
    (∃ gs, Compatible (rows bs 0) gs ∧ counts gs rule = c) := by
  simp only [projects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have valid := eligible_rows ok.1.1 0
  have eq : (choices rs t).map profile = (choices (rows bs 0) rule).map profile := ok.2
  rw [← possibilities_iff he,← possibilities_iff valid]
  simp only [possibilities,List.mem_map,combinations_iff]
  exact ⟨fun ⟨w,hw,hc⟩ => ⟨w,feasible_profiles eq hw,hc⟩,
    fun ⟨w,hw,hc⟩ => ⟨w,feasible_profiles eq.symm hw,hc⟩⟩

def Possible (rs : List Row) (t : Rule) (c : Nat × Nat) :=
  ∃ fs, Compatible rs fs ∧ counts fs t = c

theorem projected_claim {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    {t : Rule} {bs : List Nat} (ok : projects rs t bs = true) (p q k code : Nat) :
    JustifiedFor rs t p q k code ↔ Justified (rows bs 0) p q k code := by
  have eq : Possible rs t = Possible (rows bs 0) rule :=
    funext fun c => propext (projection_exact he ok c)
  have reduce (data : List Row) (terms : Rule) :
      JustifiedFor data terms p q k code ↔
        ((code = 1 ↔ ∀ c, Possible data terms c → c.2 < k) ∧
         (code = 2 ↔ (∃ c, Possible data terms c ∧ c.2 < k) ∧
                   (∃ c, Possible data terms c ∧ k ≤ c.2)) ∧
         ((∀ c, Possible data terms c → k ≤ c.2) →
          (code = 3 ↔ ∀ c, Possible data terms c → passes p q k c = true) ∧
          (code = 4 ↔ ∀ c, Possible data terms c → passes p q k c ≠ true) ∧
          (code = 5 ↔ (∃ c, Possible data terms c ∧ passes p q k c = true) ∧
                     (∃ c, Possible data terms c ∧ passes p q k c ≠ true)))) := by
    have all (P : Nat × Nat → Prop) :
        (∀ c, Possible data terms c → P c) ↔
        ∀ fs, Compatible data fs → P (counts fs terms) :=
      ⟨fun h fs hf => h _ ⟨fs,hf,rfl⟩,fun h _ ⟨fs,hf,hc⟩ => hc ▸ h fs hf⟩
    have ex (P : Nat × Nat → Prop) :
        (∃ c, Possible data terms c ∧ P c) ↔
        ∃ fs, Compatible data fs ∧ P (counts fs terms) := by
      constructor
      · rintro ⟨_,⟨fs,hf,rfl⟩,h⟩; exact ⟨fs,hf,h⟩
      · rintro ⟨fs,hf,h⟩; exact ⟨_,⟨fs,hf,rfl⟩,h⟩
    have both (P Q : List Row → Prop) :
        (∃ x, Compatible data x ∧ ∃ y, Compatible data y ∧ P x ∧ Q y) ↔
        (∃ x, Compatible data x ∧ P x) ∧ (∃ y, Compatible data y ∧ Q y) := by
      constructor
      · rintro ⟨x,hx,y,hy,px,qy⟩; exact ⟨⟨x,hx,px⟩,⟨y,hy,qy⟩⟩
      · rintro ⟨⟨x,hx,px⟩,⟨y,hy,qy⟩⟩; exact ⟨x,hx,y,hy,px,qy⟩
    simp only [all,ex,JustifiedFor,binaryClaim,DTYCA.Warrants,Subtype.forall,Subtype.exists,
      exists_prop,true_and,both,ne_eq]
  unfold Justified
  rw [reduce,reduce,eq]

#print axioms projection_exact
#print axioms projected_claim
end Wire
