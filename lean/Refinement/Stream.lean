import Refinement.Decision
import Wire

open Aeneas Std Result Analysis Wire
namespace TycaProof
set_option maxHeartbeats 1500000

theorem decide_observations (bs : List Nat) (valid : ∀ b ∈ bs, b ≤ 9)
    (l h k : U64) (p q : U32)
    (hk : 0 < k.val) (hp : p.val ≤ q.val) (hq : 0 < q.val)
    (a b c d : U64)
    (hl : l.val = number bs 2) (hh : h.val = number bs 3)
    (ha : a.val = number bs 4) (hb : b.val = number bs 5)
    (hc : c.val = number bs 6) (hd : d.val = number bs 7) :
    TycaRust.assess_bounds (decide (number bs 1 = 0)) (l,h) k (a,b) (c,d) (p,q)
      ⦃ r => Response bs p.val q.val k.val r.val ⦄ := by
  have good : ¬ (p.val > q.val ∨ q.val = 0 ∨ k.val = 0 ∨ ¬ (∀ b ∈ bs, b ≤ 9)) := by
    exact fun h => h.elim (Nat.not_lt.mpr hp) fun h => h.elim (Nat.ne_of_gt hq) fun h =>
      h.elim (Nat.ne_of_gt hk) (fun bad => bad valid)
  simp only [Response,good,ite_false,Wire.present]
  by_cases out : 9 ∈ bs
  · simp only [out,not_true_eq_false,decide_false,ite_true]
    unfold TycaRust.assess_bounds
    step with meets_refines
    step with meets_refines
    step with decision_refines
    simp_all [classify]
  · have legal : ∀ x ∈ bs, x < 9 := by
      intro x hx
      have := valid x hx
      have ne : x ≠ 9 := by rintro rfl; exact out hx
      omega
    have he := eligible_rows legal 0
    obtain ⟨range,lo,hi⟩ := counts_exact legal 0
    rw [← hl,← hh] at range
    rw [← ha,← hb] at lo
    rw [← hc,← hd] at hi
    simp only [out,not_false_eq_true,decide_true,ite_false]
    have diag := assess_support he rule l h k p q range a b c d
    by_cases sup : k.val ≤ l.val
    · have cls := assess_datasets he rule l h k p q hk hp hq range sup a b c d lo.symm hi.symm
      exact WP.spec_mono (WP.spec_and diag cls) fun _ result =>
        ⟨result.1.1,result.1.2,fun _ => result.2⟩
    · have least := (support_exact he rule).1
      rw [range] at least
      obtain ⟨fs,hf,eq⟩ := least
      exact WP.spec_mono diag fun _ result =>
        ⟨result.1,result.2,fun all => False.elim (sup (by have hmin := all fs hf; rw [eq] at hmin; exact hmin))⟩

#print axioms decide_observations
end TycaProof
