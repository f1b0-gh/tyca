import TycaRust.Code.Funs
import Fields

open Aeneas Std Result Fields
namespace TycaProof
set_option maxHeartbeats 1800000

def within (values : Aeneas.Std.Slice U8) (columns : Aeneas.Std.Slice Usize)
    (n : Nat) : Prop :=
  ∀ j < n, ∀ c, columns.val[j]? = some c → c.val < values.length

def selected (values : Aeneas.Std.Slice U8) (columns : Aeneas.Std.Slice Usize) (n : Nat) :=
  (columns.val.take n).map fun c => ((values.val[c.val]?).map (·.val)).getD 0

/-- All indices are checked before use. The outcome may be the 64th column.
    Error and success specifications are disjoint and cover every slice. -/
theorem column_mask_refines (values : Aeneas.Std.Slice U8)
    (columns : Aeneas.Std.Slice Usize) (wanted : U8) :
    TycaRust.column_mask values columns wanted ⦃ r =>
      match r with
      | none => 64 < columns.length ∨ ¬within values columns columns.length
      | some bits => columns.length ≤ 64 ∧ within values columns columns.length ∧
        bits.val = mask (selected values columns columns.length) wanted.val ⦄ := by
  simp only [TycaRust.column_mask]
  split
  · rw [WP.spec_ok]
    exact Or.inl (by scalar_tac)
  have size : columns.length ≤ 64 := by scalar_tac
  unfold TycaRust.column_mask_loop
  apply loop.spec_decr_nat (fun x => columns.length - x.1.val)
    (fun x => x.1.val ≤ columns.length ∧ within values columns x.1.val ∧
      x.2.val = mask (selected values columns x.1.val) wanted.val)
  · rintro ⟨i,w⟩ ⟨hi,ok,eq⟩
    dsimp only at hi ok eq
    simp only [TycaRust.column_mask_loop.body]
    split
    · have lt : i.val < columns.val.length := by scalar_tac
      step as ⟨c,hc⟩
      have elem : columns.val[i.val]? = some c := by simp [hc]
      split
      · rw [WP.spec_ok]
        exact Or.inr fun all => (Nat.not_lt_of_ge (by scalar_tac)) (all _ lt _ elem)
      have bound : c.val < values.val.length := by scalar_tac
      step as ⟨v,hv⟩
      have next : within values columns (i.val+1) := by
        intro j hj d hd
        by_cases same : j = i.val
        · rw [same,elem] at hd
          cases hd
          exact bound
        exact ok j (by omega) d hd
      have sel : selected values columns (i.val+1) = selected values columns i.val ++ [v.val] := by
        unfold selected
        rw [List.take_succ_eq_append_getElem lt]
        simp [← hc,hv,List.getElem?_eq_getElem bound]
      have safe : w.val < 2 ^ 63 := by
        change w.val = _ at eq
        rw [eq]
        refine Nat.lt_of_lt_of_le (pack_bound _ _) (Nat.pow_le_pow_right (by decide) ?_)
        change columns.val.length ≤ 64 at size
        simp [selected]; omega
      have advance (j : Usize) (b : U64) (hj : j.val = i.val + 1)
          (hb : b.val = w.val * 2 + (v.val == wanted.val).toNat) :
          within values columns j.val ∧
          b.val = mask (selected values columns j.val) wanted.val := by
        rw [hj,hb,sel]
        unfold mask at *
        rw [pack_last,Nat.mul_comm w.val]
        exact ⟨next,by rw [show w.val = _ from eq]⟩
      split
      · simp only [bind_ok]
        step
        step as ⟨b,hb⟩
        step as ⟨j,hj⟩
        have h := advance j b hj (by simp_all)
        exact ⟨by scalar_tac,h.1,h.2,by scalar_tac⟩
      · simp only [bind_ok]
        step
        step as ⟨b,hb⟩
        step as ⟨j,hj⟩
        have ne : (v.val == wanted.val) = false := by simp; scalar_tac
        have h := advance j b hj (by rw [ne]; scalar_tac)
        exact ⟨by scalar_tac,h.1,h.2,by scalar_tac⟩
    · rw [WP.spec_ok]
      have done : i.val = columns.length := by scalar_tac
      rw [← done]
      exact ⟨by omega,ok,eq⟩
  · simp [selected,within,mask,pack]

/-- Use the three actual calls made by the binary row constructor. A zero
    observation and a missing or inapplicable value can have the same low
    data bit, but their eligibility and observation predicates differ. -/
theorem field_masks (values : Aeneas.Std.Slice U8) (columns : Aeneas.Std.Slice Usize)
    (r : Analysis.Row) (valid : ∀ v ∈ r.y :: r.x, v ≤ 3)
    (ordered : selected values columns columns.length = r.x ++ [r.y])
    (ones absent missing : U64)
    (one : TycaRust.column_mask values columns 1#u8 = ok (some ones))
    (out : TycaRust.column_mask values columns 3#u8 = ok (some absent))
    (gap : TycaRust.column_mask values columns 2#u8 = ok (some missing)) :
    (Analysis.eligible r = true ↔ absent.val = 0) ∧
    (Analysis.observed r = true ↔ absent.val = 0 ∧ missing.val = 0) ∧
    ones.val / 2 = mask r.x 1 ∧ (ones.val % 2 = 1 ↔ r.y = 1) ∧
    missing.val / 2 = mask r.x 2 ∧ (missing.val % 2 = 1 ↔ r.y = 2) := by
  have projected (code : U8) (bits : U64)
      (run : TycaRust.column_mask values columns code = ok (some bits)) :
      bits.val = mask (r.x ++ [r.y]) code.val := by
    have h := column_mask_refines values columns code
    rw [run,WP.spec_ok] at h
    rw [← ordered]
    exact h.2.2
  rw [projected _ _ one,projected _ _ out,projected _ _ gap]
  obtain ⟨eligible,observed⟩ := Fields.status r valid
  obtain ⟨data,y⟩ := mask_outcome r.x r.y 1
  exact ⟨eligible,observed,data,y,mask_outcome r.x r.y 2⟩

#print axioms field_masks
#print axioms column_mask_refines
end TycaProof
