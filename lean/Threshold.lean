import Completions

/-! Identification and measurement for a consistency test whose matches
    cannot change. Compatible cells vary independently. -/
namespace Analysis
open Contribution

private theorem hit_step (x : Contribution) (xs : List Contribution) :
    (consistencyCounts (x::xs)).1 =
      (consistencyCounts xs).1 + if x = yes then 1 else 0 := by
  cases x <;> simp [consistencyCounts]

/-- Between any two feasible success counts, every integer is feasible.
    Change one case at a time. This statement alone says nothing about
    preservation of the denominator. -/
theorem fill_interval {ds : Choices} {u v : List Contribution}
    (hu : feasible ds u) (hv : feasible ds v) (m : Nat)
    (lo : (consistencyCounts u).1 ≤ m) (hi : m ≤ (consistencyCounts v).1) :
    ∃ w, feasible ds w ∧ (consistencyCounts w).1 = m := by
  induction hu generalizing v m with
  | nil =>
    cases hv
    exact ⟨[],.nil, Nat.le_antisymm lo hi⟩
  | @cons d c ds cs hc _ ih =>
    cases hv with
    | @cons _ b _ bs hb tail =>
      rw [hit_step] at lo hi
      let extra := if c = yes then 1 else 0
      by_cases cover : m ≤ (consistencyCounts bs).1 + extra
      · obtain ⟨w,hw,eq⟩ := ih tail (m - extra) (by unfold extra; omega) (by omega)
        exact ⟨c::w,.cons hc hw,by rw [hit_step,eq]; unfold extra; omega⟩
      · have unit : (if b = yes then 1 else 0 : Nat) ≤ 1 := by split <;> decide
        exact ⟨b::bs,.cons hb tail,by rw [hit_step]; omega⟩

/-- At fixed support, the two attained endpoints give the full set of
    attainable score fractions with the common denominator. -/
theorem fixed_interval {rs : List Row} (t : Rule) (s m : Nat)
    (he : ∀ r ∈ rs, eligible r = true)
    (fixed : supportRange (choices rs t) = (s,s)) :
    (∃ fs, Compatible rs fs ∧ counts fs t = (m,s)) ↔
      (endpoint (choices rs t) low).1 ≤ m ∧ m ≤ (endpoint (choices rs t) high).1 := by
  constructor
  · rintro ⟨fs,hf,h⟩
    have hw := (feasible_iff he t _).mpr ⟨fs,hf,rfl⟩
    have ord := sharp (show 0 ≤ (1 : Nat) by decide) hw
    simp only [margin_identity,counts_eq hf,h] at ord
    unfold endpoint
    omega
  · rintro ⟨lo,hi⟩
    obtain ⟨l,h⟩ := attained _ (choices_nonempty he t)
    obtain ⟨w,hw,eq⟩ := fill_interval l h m lo hi
    obtain ⟨fs,hf,e⟩ := realised_counts he hw
    have bound := support_bounds hw
    rw [fixed] at bound
    exact ⟨fs,hf,e.trans (Prod.ext eq (Nat.le_antisymm bound.2 bound.1))⟩

namespace Threshold

/-- An outcome question consumes one unmeasured, certain match. The investigator
    may stop in different rounds on the two branches. The parameter k is the
    required integer success count after applying the inclusive cutoff. -/
inductive Resolves (k : Nat) : Nat → Nat → Nat → Prop
  | positive {h n budget} : k ≤ h → Resolves k h n budget
  | negative {h n budget} : h + n < k → Resolves k h n budget
  | ask {h n budget} : Resolves k h n budget → Resolves k (h+1) n budget →
      Resolves k h (n+1) (budget+1)

/-- In an open claim, some reply keeps the claim open until the last case.
    Asking in any order and stopping at either boundary achieves this bound. -/
theorem individual_cost (k h n budget : Nat) :
    Resolves k h n budget ↔ k ≤ h ∨ h + n < k ∨ n ≤ budget := by
  constructor
  · intro plan
    induction plan with
    | positive ok => omega
    | negative ok => omega
    | ask _ _ noCase yesCase => omega
  · rintro (good|bad|enough)
    · exact .positive good
    · exact .negative bad
    · induction n generalizing budget h with
      | zero =>
        by_cases pos : k ≤ h
        · exact .positive pos
        · exact .negative (by omega)
      | succ n ih =>
        cases budget with
        | zero => omega
        | succ b => exact .ask (ih _ _ (by omega)) (ih _ _ (by omega))

theorem stopping_rule {k h n : Nat} (openClaim : h < k ∧ k ≤ h+n)
    (yes no : Nat) (answers : yes + no ≤ n) :
    (k ≤ h + yes ↔ k - h ≤ yes) ∧
    (h + yes + (n - (yes + no)) < k ↔ h+n-k+1 ≤ no) ∧
    (∀ budget, Resolves k h n budget ↔ n ≤ budget) := by
  refine ⟨by omega,by omega,fun budget => ?_⟩
  rw [individual_cost]
  omega

end Threshold
#print axioms fixed_interval
#print axioms Threshold.individual_cost
#print axioms Threshold.stopping_rule
end Analysis
