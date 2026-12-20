import Std

/-!
W stands for the compatible completions of one
fixed evidence record under the declared assumptions. The caller must
justify that representation and check the support of any numerical claim.
No executable, causal or population assumption is proved here.
-/
namespace DTYCA

inductive Verdict where
  | proved | refuted | underdetermined | inapplicable

/-- Only an applicable claim has a truth predicate on completions. -/
structure Claim (W : Type) where
  applies : Prop
  holds : applies → W → Prop

variable {W : Type}

def Warrants (q : Claim W) : Verdict → Prop
  | .proved => ∃ a : q.applies, ∀ w, q.holds a w
  | .refuted => ∃ a : q.applies, ∀ w, ¬ q.holds a w
  | .underdetermined => ∃ a : q.applies, ∃ u v, q.holds a u ∧ ¬ q.holds a v
  | .inapplicable => ¬ q.applies

/-- The witness rules out an empty set of compatible completions. -/
theorem unique_verdict (q : Claim W) (w₀ : W) :
    ∃ v, Warrants q v ∧ ∀ u, Warrants q u → u = v := by
  classical
  by_cases a : q.applies
  · by_cases yes : ∀ w, q.holds a w
    · refine ⟨.proved, ⟨a, yes⟩, ?_⟩
      have positive := yes w₀
      intro u h
      cases u <;> simp only [Warrants] at h <;> grind
    · by_cases no : ∀ w, ¬ q.holds a w
      · refine ⟨.refuted, ⟨a, no⟩, ?_⟩
        intro u h
        cases u <;> simp only [Warrants] at h <;> grind
      · obtain ⟨v, hv⟩ := Classical.not_forall.mp yes
        obtain ⟨u, hu⟩ := Classical.not_forall.mp no
        refine ⟨.underdetermined, ⟨a, u, v, Classical.byContradiction hu, hv⟩, ?_⟩
        intro s h
        cases s <;> simp only [Warrants] at h <;> grind
  · refine ⟨.inapplicable, a, ?_⟩
    intro u h
    cases u <;> simp only [Warrants] at h <;> grind

/-- A transcript identifies the truth exactly when it distinguishes
    every pair of compatible completions with opposite truth values. -/
theorem resolves_iff {R : Type} (P : W → Prop) (reply : W → R) :
    (∃ infer : R → Prop, ∀ w, infer (reply w) ↔ P w) ↔
    ∀ u v, P u → ¬ P v → reply u ≠ reply v := by
  constructor
  · rintro ⟨infer, ok⟩ u v hu hv eq
    have h := (ok u).mpr hu
    rw [eq] at h
    exact hv ((ok v).mp h)
  · intro sep
    refine ⟨fun r => ∃ u, P u ∧ reply u = r, ?_⟩
    intro w
    constructor
    · rintro ⟨u, hu, eq⟩
      exact Classical.byContradiction fun hw => sep u w hu hw eq
    · exact fun hw => ⟨w, hw, rfl⟩

/- B2 §2.1. The first three matches succeeded. If there was a vote,
   the extra case is a fourth match. E restricts its observed outcome.
   The examples instantiate only the two stated, positive cutoffs. -/
def extension (vote : Bool) (E : Bool → Prop) (p d : Nat) :
    Claim { y : Bool // E y } where
  applies := vote = true
  holds := fun _ y => p * 4 ≤ d * (3 + if y.val then 1 else 0)

theorem four_cases :
    Warrants (extension true (· = true) 1 1) .proved ∧
    Warrants (extension true (· = false) 1 1) .refuted ∧
    Warrants (extension true (fun _ => True) 1 1) .underdetermined ∧
    Warrants (extension false (fun _ => True) 1 1) .inapplicable ∧
    Warrants (extension true (fun _ => True) 3 4) .proved := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_, ⟨rfl, ?_⟩⟩
  · rintro ⟨_, rfl⟩
    simp [extension]
  · rintro ⟨_, rfl⟩
    simp [extension]
  · exact ⟨rfl, ⟨true, trivial⟩, ⟨false, trivial⟩, by simp [extension], by simp [extension]⟩
  · simp [Warrants, extension]
  · rintro ⟨y, _⟩
    cases y <;> simp [extension]

#print axioms unique_verdict
#print axioms resolves_iff
#print axioms four_cases
end DTYCA
