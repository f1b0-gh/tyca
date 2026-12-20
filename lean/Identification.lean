import Wire
import Threshold

namespace Wire
open Analysis

/-- A fixed support interval with a positive denominator identifies every
    attainable score in a named field. For zero support this identifies counts
    only. All occurrences of a repeated condition are filled jointly. -/
theorem projected_interval {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    {t : Rule} {bs : List Nat} (ok : projects rs t bs = true)
    (fixed : number bs 2 = number bs 3) (m : Nat) :
    (∃ fs, Compatible rs fs ∧ counts fs t = (m,number bs 2)) ↔
      number bs 4 ≤ m ∧ m ≤ number bs 6 := by
  rw [projection_exact he ok]
  simp only [projects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have valid := ok.1.1
  obtain ⟨support,lo,hi⟩ := counts_exact valid 0
  rw [← fixed] at support
  rw [fixed_interval rule _ _ (eligible_rows valid 0) support,lo,hi]

/-- At fixed support, the difference between the two extremal counts is
    exactly the number of cases that match and have an unmeasured outcome. -/
theorem unknown_count {bs : List Nat} (h : ∀ b ∈ bs, b < 9)
    (fixed : number bs 2 = number bs 3) :
    number bs 6 = number bs 4 + bs.count 5 := by
  suffices general : number bs 2 ≤ number bs 3 ∧
      (number bs 2 = number bs 3 → number bs 6 = number bs 4 + bs.count 5) from
    general.2 fixed
  clear fixed
  induction bs with
  | nil => simp [number]
  | cons b bs ih =>
    obtain ⟨le,eq⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have valid := h b (by simp)
    have cases9 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
        b = 6 ∨ b = 7 ∨ b = 8 := by omega
    unfold number at le eq ⊢
    rcases cases9 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [List.filter_cons,List.count_cons] <;>
      simp [flag] at le eq ⊢ <;> omega

#print axioms projected_interval
#print axioms unknown_count
/-- Minimum integer numerator at a positive denominator. -/
def required (s p q : Nat) := (s*p + q - 1) / q

theorem required_iff (s p q h : Nat) (hq : 0 < q) :
    required s p q ≤ h ↔ s*p ≤ h*q := by
  unfold required
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,Nat.succ_mul]
  omega

/-- At fixed, sufficient support the open verdict is exactly a crossing
    of the required success count. -/
theorem crossing {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    {t : Rule} {bs : List Nat} (ok : projects rs t bs = true)
    (fixed : number bs 2 = number bs 3)
    {p q k : Nat} (hq : 0 < q) (support : k ≤ number bs 2) :
    DTYCA.Warrants (binaryClaim rs t p q k) .underdetermined ↔
      number bs 4 < required (number bs 2) p q ∧
        required (number bs 2) p q ≤ number bs 6 := by
  have valid : ∀ b ∈ bs, b < 9 := by
    simp only [projects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1
  have all (fs) (hf : Compatible rs fs) : (counts fs t).2 = number bs 2 := by
    obtain ⟨gs,hg,e⟩ := (projection_exact he ok _).mp ⟨fs,hf,rfl⟩
    have bd := (support_exact (eligible_rows valid 0) rule).2.2 gs hg
    rw [e,(counts_exact valid 0).1,← fixed] at bd
    exact Nat.le_antisymm bd.2 bd.1
  have eq (fs) (hf : Compatible rs fs) :
      passes p q k (counts fs t) = true ↔ required (number bs 2) p q ≤ (counts fs t).1 := by
    simp [passes,all fs hf,support,required_iff _ _ _ _ hq]
  constructor
  · rintro ⟨_,⟨fs,hf⟩,⟨gs,hg⟩,yes,no⟩
    have lo := ((projected_interval he ok fixed (counts gs t).1).mp
      ⟨gs,hg,Prod.ext rfl (all gs hg)⟩).1
    have hi := ((projected_interval he ok fixed (counts fs t).1).mp
      ⟨fs,hf,Prod.ext rfl (all fs hf)⟩).2
    exact ⟨Nat.lt_of_le_of_lt lo (Nat.lt_of_not_ge (fun h => no ((eq gs hg).mpr h))),
      Nat.le_trans ((eq fs hf).mp yes) hi⟩
  · rintro ⟨lo,hi⟩
    have le := Nat.le_trans (Nat.le_of_lt lo) hi
    obtain ⟨fs,hf,lower⟩ := (projected_interval he ok fixed _).mpr ⟨Nat.le_refl _,le⟩
    obtain ⟨gs,hg,upper⟩ := (projected_interval he ok fixed _).mpr ⟨le,Nat.le_refl _⟩
    exact ⟨trivial,⟨gs,hg⟩,⟨fs,hf⟩,(eq gs hg).mpr (by rw [upper]; exact hi),
      fun h => (Nat.not_le_of_lt lo) (by simpa [lower] using (eq fs hf).mp h)⟩

theorem exact_questions {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    {t : Rule} {bs : List Nat} (ok : projects rs t bs = true)
    (fixed : number bs 2 = number bs 3)
    {p q k : Nat} (hq : 0 < q) (support : k ≤ number bs 2)
    (openClaim : DTYCA.Warrants (binaryClaim rs t p q k) .underdetermined)
    (budget : Nat) :
    Threshold.Resolves (required (number bs 2) p q) (number bs 4) (bs.count 5) budget ↔
      bs.count 5 ≤ budget := by
  have bounds := (crossing he ok fixed hq support).mp openClaim
  have valid : ∀ b ∈ bs, b < 9 := by
    simp only [projects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1
  rw [unknown_count valid fixed] at bounds
  exact (Threshold.stopping_rule bounds 0 0 (by omega)).2.2 budget

#print axioms required_iff
#print axioms crossing
#print axioms exact_questions

end Wire
