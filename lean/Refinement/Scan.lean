import TycaRust.Code.Funs
import Wire

open Aeneas Std Result Wire
namespace TycaProof
set_option maxHeartbeats 2500000

def Selects (s : U8) : Prop :=
  ∀ c, TycaRust.contributes c s = ok (flag s.val c.val)
private theorem boolNat (x y : Nat) : (x == y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp


theorem statistics :
    Selects 0#u8 ∧ Selects 1#u8 ∧ Selects 2#u8 ∧ Selects 3#u8 ∧
    Selects 4#u8 ∧ Selects 5#u8 ∧ Selects 6#u8 ∧ Selects 7#u8 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b
    change ok (decide (b > 9#u8)) = _
    simp [flag]
  · intro b
    change ok (decide (b = 9#u8)) = _
    simp [flag,UScalar.eq_equiv,boolNat]
  · intro b
    change (if 3#u8 ≤ b then (if b ≤ 5#u8 then ok true else ok false) else ok false) = _
    split_ifs <;> simp_all [flag]
  · intro b
    change (if 3#u8 ≤ b then (if b ≤ 8#u8 then ok true else ok false) else ok false) = _
    split_ifs <;> simp_all [flag]
  · intro b
    change ok (decide (b = 4#u8)) = _
    simp [flag,UScalar.eq_equiv,boolNat]
  · intro b
    change Aeneas.Std.bind (if 3#u8 ≤ b then (if b ≤ 6#u8 then ok true else ok false) else ok false)
      (fun x => if x then ok true else ok (decide (b = 8#u8))) = _
    split_ifs <;> simp_all [flag,UScalar.eq_equiv,boolNat]
  · intro b
    change (if b = 4#u8 then ok true else if b = 5#u8 then ok true else
      if b = 7#u8 then ok true else ok (decide (b = 8#u8))) = _
    split_ifs <;> simp_all [flag,UScalar.eq_equiv,boolNat]
  · intro b
    change Aeneas.Std.bind (if 3#u8 ≤ b then (if b ≤ 5#u8 then ok true else ok false) else ok false)
      (fun x => if x then ok true else if b = 7#u8 then ok true else ok (decide (b = 8#u8))) = _
    split_ifs <;> simp_all [flag,UScalar.eq_equiv,boolNat]

def tailBytes (cells : Aeneas.Std.Slice U8) (i : Nat) :=
  (cells.val.drop i).map (·.val)

theorem tally_refines (cells : Aeneas.Std.Slice U8) (start : Usize)
    (s : U8) (select : Selects s) :
    TycaRust.tally cells start s ⦃ r =>
      r.val = number (tailBytes cells start.val) s.val ⦄ := by
  unfold TycaRust.tally TycaRust.tally_loop
  have limit : cells.val.length ≤ U64.max := by
    have bound := Aeneas.Std.Slice.length_ineq cells
    rcases Usize.bounds_eq with eq|eq <;> rw [eq] at bound <;> scalar_tac
  apply loop.spec_decr_nat (fun x => x.1.val)
    (fun x => x.1.val ≤ cells.length ∧ min start.val cells.length ≤ x.1.val ∧
      x.2.val ≤ cells.length - x.1.val ∧
      x.2.val = number (tailBytes cells x.1.val) s.val)
  · rintro ⟨i,n⟩ ⟨hi,hmin,hn,eq⟩
    simp only [TycaRust.tally_loop.body]
    split
    · step as ⟨j,hj⟩
      have hj' : j.val < cells.val.length := by scalar_tac
      step as ⟨c,hc⟩
      have tail : tailBytes cells j.val = c.val :: tailBytes cells i.val := by
        unfold tailBytes
        rw [List.drop_eq_getElem_cons hj',show j.val + 1 = i.val by scalar_tac]
        simp_all
      rw [select]
      simp only [bind_ok]
      split
      · step
        simp_all [number]
        scalar_tac
      · simp_all [number]
        scalar_tac
    · simp
      by_cases h : start.val ≤ cells.length
      · have : i.val = start.val := by scalar_tac
        simpa [this] using eq
      · have : i.val = cells.length := by scalar_tac
        have hdrop : cells.val.length ≤ start.val := by scalar_tac
        simp [tailBytes,List.drop_eq_nil_of_le hdrop,number]
        scalar_tac
  · simp [tailBytes,number]

#print axioms tally_refines
end TycaProof
