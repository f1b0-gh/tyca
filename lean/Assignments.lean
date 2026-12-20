import Std

/-! Order-theoretic characterisation of the transition used by exhaustive
    term search and by enumeration of unknown cells in a disjunction. -/
namespace Assignments

def allowed (mask a : Nat) := a &&& mask = a

theorem down {mask a : Nat} (h : allowed mask a) :
    allowed (mask / 2) (a / 2) := by
  unfold allowed at *
  rw [← Nat.and_div_two, h]

theorem previous {mask current a : Nat}
    (hc : allowed mask current) (ha : allowed mask a) (lt : a < current) :
    a ≤ (current - 1) &&& mask := by
  induction current using Nat.strongRecOn generalizing mask a with
  | ind n ih =>
    have hc' := down hc
    have ha' := down ha
    have half : ((n-1) &&& mask) / 2 = (n-1)/2 &&& mask/2 := Nat.and_div_two
    by_cases odd : n % 2 = 1
    · have eq : (n-1)/2 = n/2 := by omega
      unfold allowed at hc'
      rw [eq,hc'] at half
      omega
    · have less : a/2 < n/2 := by omega
      have prior := ih (n/2) (by omega) hc' ha' less
      have eq : (n-1)/2 = n/2 - 1 := by omega
      rw [eq] at half
      have last : a % 2 = 1 → ((n-1) &&& mask) % 2 = 1 := by
        intro bit
        have both : (a &&& mask) % 2 = 1 := by rw [ha, bit]
        exact Nat.and_mod_two_eq_one.mpr ⟨by omega,(Nat.and_mod_two_eq_one.mp both).2⟩
      omega

theorem greatest {mask current : Nat} (h : allowed mask current) (pos : current ≠ 0) :
    let a := (current - 1) &&& mask
    allowed mask a ∧ a < current ∧ ∀ b, allowed mask b → b < current → b ≤ a := by
  refine ⟨?_,?_,fun _ hb lt => previous h hb lt⟩
  · simp [allowed,Nat.and_assoc]
  · exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)

end Assignments
