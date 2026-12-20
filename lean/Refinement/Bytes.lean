import Refinement.Scan
import Refinement.Stream

open Aeneas Std Result Wire
namespace TycaProof
set_option maxHeartbeats 3000000

def accurate (xs : List Nat) (r : TycaRust.Evidence) : Prop :=
  r.range.1.val = number xs 2 ∧ r.range.2.val = number xs 3 ∧
  r.lower.1.val = number xs 4 ∧ r.lower.2.val = number xs 5 ∧
  r.upper.1.val = number xs 6 ∧ r.upper.2.val = number xs 7

theorem evidence_refines (cells : Aeneas.Std.Slice U8) (start : Usize)
    (p q : U32) (k : U64) :
    TycaRust.evidence cells start p q k ⦃ r =>
      accurate (tailBytes cells start.val) r ∧
      if start.val > cells.length then r.code.val = 255
      else Response (tailBytes cells start.val) p.val q.val k.val r.code.val ⦄ := by
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7⟩ := statistics
  unfold TycaRust.evidence
  apply WP.spec_bind (tally_refines cells start _ s2)
  intro l hl
  apply WP.spec_bind (tally_refines cells start _ s3)
  intro h hh
  apply WP.spec_bind (tally_refines cells start _ s4)
  intro a ha
  apply WP.spec_bind (tally_refines cells start _ s5)
  intro b hb
  apply WP.spec_bind (tally_refines cells start _ s6)
  intro c hc
  apply WP.spec_bind (tally_refines cells start _ s7)
  intro d hd
  dsimp only
  have acc (code : U8) : accurate (tailBytes cells start.val)
      ⟨(l,h),(a,b),(c,d),code⟩ := ⟨hl,hh,ha,hb,hc,hd⟩
  split
  · simp_all [accurate]
  rename_i inbounds
  have hstart : start.val ≤ cells.length := by scalar_tac
  simp only [Nat.not_lt.mpr hstart,ite_false]
  split
  · rename_i gt
    have bad : p.val > q.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨acc _,by simp [Response,bad]⟩
  split
  · rename_i den
    have bad : q.val = 0 := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨acc _,by simp [Response,bad]⟩
  split
  · have bad : k.val = 0 := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨acc _,by simp [Response,bad]⟩
  apply WP.spec_bind (tally_refines cells start _ s0)
  intro invalid hi
  split
  · have bad : ¬ (∀ x ∈ tailBytes cells start.val, x ≤ 9) := by
      rw [← Wire.valid]
      change invalid.val = number (tailBytes cells start.val) 0 at hi
      scalar_tac
    rw [WP.spec_ok]
    exact ⟨acc _,by simp [Response,bad]⟩
  have valid : ∀ x ∈ tailBytes cells start.val, x ≤ 9 := by
    rw [← Wire.valid]
    change invalid.val = number (tailBytes cells start.val) 0 at hi
    scalar_tac
  apply WP.spec_bind (tally_refines cells start _ s1)
  intro outside ho
  have eq : decide (outside = 0#u64) = decide (number (tailBytes cells start.val) 1 = 0) := by
    change outside.val = number (tailBytes cells start.val) 1 at ho
    simp [← ho,UScalar.eq_equiv]
  rw [eq]
  apply WP.spec_bind (decide_observations _ valid l h k p q (by scalar_tac)
    (by scalar_tac) (by scalar_tac) a b c d hl hh ha hb hc hd)
  intro code result
  rw [WP.spec_ok]
  exact ⟨acc code, result⟩

theorem decide_bytes_refines (input : Aeneas.Std.Slice U8) :
    TycaRust.decide_bytes input ⦃ r => Accepts (input.val.map (·.val)) r.val ⦄ := by
  simp only [TycaRust.decide_bytes]
  split
  · have lt : input.val.length < 3 := by scalar_tac
    rw [WP.spec_ok]
    generalize input.val = xs at *
    match xs with
    | [] | [_] | [_,_] => rfl
    | _::_::_::_ => simp at lt; omega
  · have size : 3 ≤ input.val.length := by scalar_tac
    step as ⟨a,ha⟩
    step as ⟨p,hp⟩
    step as ⟨b,hb⟩
    step as ⟨q,hq⟩
    step as ⟨c,hc⟩
    step as ⟨k,hk⟩
    apply WP.spec_bind (evidence_refines input 3#usize p q k)
    intro r result
    have ans := result.2
    rw [WP.spec_ok]
    have shape : input.val = a :: b :: c :: input.val.drop 3 := by
      have hd := List.take_append_drop 3 input.val
      have ht : input.val.take 3 = [a,b,c] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hx hy
          have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hy; omega
          rcases this with rfl|rfl|rfl <;> simp_all
      rw [ht] at hd
      exact hd.symm
    rw [shape]
    simpa [Accepts,tailBytes,Nat.not_lt.mpr size,hp,hq,hk] using ans

/-- Given a checked projection of an arbitrary disjunction, the Rust result
    applies to the compatible datasets of the original field. There are no
    hypotheses about support or about which assignment is extremal. -/
theorem evidence_for_rule (cells : Aeneas.Std.Slice U8) (p q : U32) (k : U64)
    (hp : p.val ≤ q.val) (hq : 0 < q.val) (hk : 0 < k.val)
    {rs : List Analysis.Row} (eligible : ∀ r ∈ rs, Analysis.eligible r = true)
    (t : Analysis.Rule) (proj : projects rs t (tailBytes cells 0) = true) :
    TycaRust.evidence cells 0#usize p q k ⦃ r =>
      JustifiedFor rs t p.val q.val k.val r.code.val ⦄ := by
  apply WP.spec_mono (evidence_refines cells 0#usize p q k)
  intro r hr
  have h := hr.2
  have valid : ∀ x ∈ tailBytes cells 0, x < 9 := by
    simp only [projects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at proj
    exact proj.1.1
  have good : ¬ (p.val > q.val ∨ q.val = 0 ∨ k.val = 0 ∨
      ¬ (∀ b ∈ tailBytes cells 0, b ≤ 9)) :=
    fun bad => bad.elim (Nat.not_lt.mpr hp) fun bad => bad.elim (Nat.ne_of_gt hq)
      fun bad => bad.elim (Nat.ne_of_gt hk) (fun nope => nope fun x hx => (valid x hx).le)
  have inside : 9 ∉ tailBytes cells 0 := fun mem => Nat.lt_irrefl _ (valid 9 mem)
  apply (projected_claim eligible proj _ _ _ _).mpr
  change (if 0 > cells.length then r.code.val = 255 else
    Response (tailBytes cells 0) p.val q.val k.val r.code.val) at h
  rw [ite_eq_right (Nat.not_lt_zero _),Response,ite_eq_right good,ite_eq_right inside] at h
  exact h

#print axioms evidence_for_rule
#print axioms evidence_refines
#print axioms decide_bytes_refines
end TycaProof
