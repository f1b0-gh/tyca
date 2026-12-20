import Refinement.Bytes
import Identification

open Aeneas Std Result Wire
namespace TycaProof

/-- Connect the actual Rust endpoint counts to identification on the original
    disjunction. This remains a statement about count pairs at zero support. -/
theorem evidence_interval (cells : Aeneas.Std.Slice U8) (p q : U32) (k : U64)
    {rs : List Analysis.Row} (eligible : ∀ r ∈ rs, Analysis.eligible r = true)
    (t : Analysis.Rule) (proj : projects rs t (tailBytes cells 0) = true) :
    TycaRust.evidence cells 0#usize p q k ⦃ r =>
      r.range.1.val = r.range.2.val →
      ∀ m, (∃ fs, Analysis.Compatible rs fs ∧ Analysis.counts fs t = (m,r.range.1.val)) ↔
        r.lower.1.val ≤ m ∧ m ≤ r.upper.1.val ⦄ := by
  apply WP.spec_mono (evidence_refines cells 0#usize p q k)
  intro r h fixed m
  obtain ⟨hl,hh,lo,_,hi,_⟩ := h.1
  rw [hl,lo,hi]
  exact projected_interval eligible proj (hl.symm.trans (fixed.trans hh)) m

#print axioms evidence_interval
end TycaProof
