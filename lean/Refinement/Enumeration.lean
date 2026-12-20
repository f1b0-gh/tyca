import TycaRust.Code.Funs
import Assignments

open Aeneas Std Result Assignments
namespace TycaProof
set_option maxHeartbeats 1500000

theorem previous_assignment_refines (mask current : U64) :
    TycaRust.previous_assignment mask current ⦃ r =>
      match r with
      | none => current.val = 0
      | some a => current.val ≠ 0 ∧ a.val = (current.val - 1) &&& mask.val ⦄ := by
  unfold TycaRust.previous_assignment
  split
  · simp_all
  · step
    step
    simp_all

/-- A trace is linked exclusively by successful calls to the extracted Rust
    transition. The terminating assignment (zero) is emitted exactly once. -/
inductive Traversal (mask : U64) : U64 → List Nat → Prop where
  | last {c} : TycaRust.previous_assignment mask c = ok none → Traversal mask c [c.val]
  | next {c a xs} : TycaRust.previous_assignment mask c = ok (some a) →
      Traversal mask a xs → Traversal mask c (c.val :: xs)

theorem traversal (mask current : U64) (hc : allowed mask.val current.val) :
    ∃ xs, Traversal mask current xs ∧ xs.Pairwise (· > ·) ∧
      ∀ a, a ∈ xs ↔ allowed mask.val a ∧ a ≤ current.val := by
  have spec := previous_assignment_refines mask current
  cases h : TycaRust.previous_assignment mask current with
  | vis e k => simp [h] at spec
  | div => simp [h] at spec
  | ret r =>
    rw [h] at spec
    cases r with
    | none =>
      have hz : current.val = 0 := by simpa only [WP.spec_ok] using spec
      refine ⟨_, .last h, by simp, ?_⟩
      intro a
      simp only [List.mem_singleton]
      exact ⟨fun e => e.symm ▸ ⟨hc,le_rfl⟩,fun h => by omega⟩
    | some a =>
      have hs : current.val ≠ 0 ∧ a.val = (current.val - 1) &&& mask.val :=
        by simpa only [WP.spec_ok] using spec
      have g := greatest hc hs.1
      dsimp only at g
      rw [← hs.2] at g
      obtain ⟨ha,lt,maximal⟩ := g
      obtain ⟨xs,trace,order,all⟩ := traversal mask a ha
      refine ⟨_, .next h trace, List.pairwise_cons.mpr ⟨?_,order⟩, ?_⟩
      · intro x hx
        exact Nat.lt_of_le_of_lt ((all x).mp hx).2 lt
      · intro x
        rw [List.mem_cons,all]
        constructor
        · rintro (rfl|⟨hx,le⟩)
          · exact ⟨hc,le_rfl⟩
          · exact ⟨hx,le.trans lt.le⟩
        · rintro ⟨hx,le⟩
          by_cases eq : x = current.val
          · exact Or.inl eq
          · exact Or.inr ⟨hx,maximal x hx (by omega)⟩
termination_by current.val

theorem assignment_complete (mask : U64) :
    ∃ xs, Traversal mask mask xs ∧ xs.Pairwise (· > ·) ∧
      ∀ a, a ∈ xs ↔ a &&& mask.val = a := by
  obtain ⟨xs,t,p,all⟩ := traversal mask mask (by simp [allowed])
  refine ⟨xs,t,p,fun a => ?_⟩
  rw [all]
  exact ⟨fun h => h.1,fun h => ⟨h,by simpa [h] using
    (Nat.and_le_right (n := a) (m := mask.val))⟩⟩

#print axioms previous_assignment_refines
#print axioms assignment_complete
end TycaProof
