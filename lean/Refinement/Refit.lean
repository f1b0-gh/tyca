import TycaRust.Code.Funs
import Refit

open Aeneas Std Result
namespace TycaProof
set_option maxHeartbeats 2000000

def rowSpec (r : Refit.Row) (out : TycaRust.RowInterval) : Prop :=
  (out.lo.val, out.hi.val) = Refit.restrictRow r false ∧
  (out.target_lo.val, out.target_hi.val) = Refit.restrictRow r true ∧
  out.split.val = Refit.split r

theorem row_exact {r : Refit.Row} {out : TycaRust.RowInterval}
    (h : rowSpec r out) (z : Int) :
    (Refit.admissible r z ↔ out.lo.val ≤ z ∧ z ≤ out.hi.val) ∧
    (Refit.admissible r z ∧ Refit.fits r z ↔
      out.target_lo.val ≤ z ∧ z ≤ out.target_hi.val) := by
  have f := Refit.row_iff r false z
  have t := Refit.row_iff r true z
  rw [← h.1] at f
  rw [← h.2.1] at t
  constructor
  · simpa using f
  · simpa using t

theorem row_interval_refines (base : I128) (up : Bool) (lo hi need : U64) (target : Bool)
    (bl : -(2^80) ≤ base.val) (bh : base.val ≤ 2^80) :
    TycaRust.row_interval base up lo hi need target ⦃ out =>
      match out with
      | none => False
      | some o => rowSpec ⟨base.val,up,lo.val,hi.val,need.val,target⟩ o ⦄ := by
  unfold TycaRust.row_interval
  have limit : TycaRust.row_interval.LIMIT = ok 1208925819614629174706176#i128 := by
    unfold TycaRust.row_interval.LIMIT
    change IScalar.shiftLeft_IScalar 1#i128 80#i32 = _
    simp [IScalar.shiftLeft_IScalar, IScalar.shiftLeft, IScalar.toNat]
    rfl
  rw [limit]
  simp
  step
  split
  · scalar_tac
  split
  · scalar_tac
  step with UScalar.hcast_inBounds_spec
  step with UScalar.hcast_inBounds_spec
  step with UScalar.hcast_inBounds_spec
  cases up <;> cases target <;> simp
  all_goals repeat' first | step | split
  all_goals simp_all [rowSpec, Refit.restrictRow, Refit.split, Refit.lower, Refit.upper]
  all_goals omega

/-- The two intersections are taken over the very same list of rows. -/
def combine (test : Bool) (start : Int × Int) :
    List TycaRust.RowInterval → Int × Int
  | [] => start
  | o :: os =>
    let b := combine test start os
    let i := if test then (o.target_lo.val, o.target_hi.val) else (o.lo.val,o.hi.val)
    (max b.1 i.1, min b.2 i.2)

inductive Represented : List Refit.Row → List TycaRust.RowInterval → Prop where
  | nil : Represented [] []
  | cons {r o rs os} : rowSpec r o → Represented rs os → Represented (r::rs) (o::os)

theorem combine_exact {rs os} (h : Represented rs os) (test : Bool)
    (start : Int × Int) (z : Int) :
    ((start.1 ≤ z ∧ z ≤ start.2) ∧
      ∀ r ∈ rs, Refit.admissible r z ∧ (test = true → Refit.fits r z)) ↔
    (combine test start os).1 ≤ z ∧ z ≤ (combine test start os).2 := by
  have eq : combine test start os = Refit.interval rs test start := by
    induction h with
    | nil => rfl
    | cons h _ ih =>
      rw [combine, Refit.interval, ih]
      cases test
      · simp only [Bool.false_eq_true, ite_false, h.1]
      · simp only [ite_true, h.2.1]
  rw [eq]
  exact Refit.exact_interval rs test start z

#print axioms combine_exact
#print axioms row_interval_refines
#print axioms row_exact
end TycaProof
