import Refinement.Reconstruct
import Margins

open Aeneas Std Result Refit
namespace TycaProof
set_option maxHeartbeats 1200000

/-- At each lower vertex the caller supplies the edge total paired with the
    computed base of its upper neighbour. This is the indexing obligation. -/
def Indexed {n : Nat} (totals : Cube n → Cube n → Nat) (base : Cube n → I128)
    (es : Cube n → Aeneas.Std.Slice (U64 × I128)) : Prop :=
  ∀ i j, Upper n i j → ∃ t : U64,
    t.val = totals i j ∧ (t,base j) ∈ (es i).val

/-- Compose successful Rust calls. No prior bound or consistency hypothesis
    on the resulting table is needed. Admissibility and labels come later. -/
theorem reconstruct_cube {n : Nat} (size : n ≤ 63)
    (totals : Cube n → Cube n → Nat) (base : Cube n → I128)
    (zero : (base (pivot n)).val = 0)
    (es : Cube n → Aeneas.Std.Slice (U64 × I128))
    (index : Indexed totals base es)
    (runs : ∀ i, i ≠ pivot n → TycaRust.reconstruct (es i) = ok (some (base i))) :
    (∀ i, -(2^80) ≤ (base i).val ∧ (base i).val ≤ 2^80) ∧
    ∀ g, Satisfies totals g ↔
      ∃ z, ∀ i, g i = atCount (base i).val (up n i) z := by
  have edges (i j : Cube n) (edge : Upper n i j) :
      (base i).val + (base j).val = (totals i j : Int) ∧ totals i j < 2^64 := by
    have away : i ≠ pivot n := by
      intro eq
      subst i
      exact no_above _ _ edge
    obtain ⟨t,ht,mem⟩ := index _ _ edge
    have checked := reconstruct_refines (es i)
    rw [runs _ away,WP.spec_ok] at checked
    have solution : solves (es i).val (base i).val := checked.1
    obtain ⟨p,hp,e⟩ := List.getElem_of_mem mem
    have sum := solution.2 p hp _ (List.getElem?_eq_getElem hp)
    rw [e] at sum
    rw [← ht]
    exact ⟨sum.2.2, by scalar_tac⟩
  have ok : Satisfies totals (fun i => (base i).val) :=
    fun i j h => (edges i j h).1
  refine ⟨fun i => ?_,compatible_edges zero ok⟩
  have bd := offset_bound n (fun i => (base i).val) zero
    (fun i j e => by
      obtain ⟨h,lt⟩ := edges i j e
      dsimp
      omega) i
  dsimp at bd
  omega

#print axioms reconstruct_cube
end TycaProof
