import TycaRust.Code.Funs
import Work

open Aeneas Std Result
namespace TycaProof
set_option maxHeartbeats 2000000

theorem charge_refines (fuel cost : U64) :
    TycaRust.charge fuel cost ⦃ r => r.map (·.val) = Work.charge fuel.val cost.val ⦄ := by
  unfold TycaRust.charge
  split
  · rw [WP.spec_ok]
    simp [Work.charge,show ¬ cost.val ≤ fuel.val by scalar_tac]
  · step as ⟨left,hleft⟩
    simp [Work.charge,show cost.val ≤ fuel.val by scalar_tac,hleft]

abbrev NameBytes := Aeneas.Std.Slice U8

theorem same_name_refines (a b : NameBytes) :
    TycaRust.same_name a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  simp only [TycaRust.same_name]
  split
  · simp only [WP.spec_ok,Bool.false_eq_true,false_iff]
    intro eq
    have := congrArg List.length eq
    scalar_tac
  have len : a.val.length = b.val.length := by scalar_tac
  unfold TycaRust.same_name_loop
  apply loop.spec_decr_nat (fun i => a.length - i.val)
    (fun i => i.val ≤ a.length ∧ ∀ j < i.val, a.val[j]? = b.val[j]?)
  · rintro i ⟨le,prior⟩
    simp only [TycaRust.same_name_loop.body]
    split
    · have ha : i.val < a.val.length := by scalar_tac
      have hb : i.val < b.val.length := by omega
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      have ax : a.val[i.val]? = some x := by simp [hx]
      have by' : b.val[i.val]? = some y := by simp [hy]
      split
      · simp only [WP.spec_ok,Bool.false_eq_true,false_iff]
        intro eq
        rw [eq,by'] at ax
        have : y = x := Option.some.inj ax
        scalar_tac
      · have xy : x = y := by scalar_tac
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        intro j hj
        by_cases h : j = i.val
        · rw [h,ax,by',xy]
        exact prior j (by omega)
    · rw [WP.spec_ok]
      apply iff_of_true rfl
      apply List.ext_getElem?
      intro j
      by_cases hj : j < i.val
      · exact prior j hj
      have he : i.val = a.val.length := by scalar_tac
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · simp

def FirstAt (n : Nat) (p : Nat → Prop) : Option Usize → Prop
  | none => ∀ j < n, ¬p j
  | some i => i.val < n ∧ p i.val ∧ ∀ j < i.val, ¬p j

theorem name_index_refines (ms : Aeneas.Std.Slice Bool) :
    TycaRust.name_index ms ⦃ r => FirstAt ms.length (fun j => ms.val[j]? = some true) r ⦄ := by
  unfold TycaRust.name_index TycaRust.name_index_loop
  apply loop.spec_decr_nat (fun i => ms.length - i.val)
    (fun i => i.val ≤ ms.length ∧ ∀ j < i.val, ms.val[j]? ≠ some true)
  · rintro i ⟨le,prior⟩
    simp only [TycaRust.name_index_loop.body]
    split
    · have lt : i.val < ms.val.length := by scalar_tac
      step as ⟨v,hv⟩
      have elem : ms.val[i.val]? = some v := by simp [hv]
      split
      · rename_i yes
        rw [WP.spec_ok]
        exact ⟨lt,by simpa only [yes] using elem,prior⟩
      · rename_i no
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        intro k hk
        by_cases same : k = i.val
        · simpa [same,elem] using no
        exact prior k (by omega)
    · rw [WP.spec_ok]
      have done : i.val = ms.length := by scalar_tac
      rw [done] at prior
      exact prior
  · simp

/-- Connect the comparison results used by the caller to the position of
    the first byte-for-byte identical name, including absence. -/
theorem lookup (names : List NameBytes) (key : NameBytes) (ms : Aeneas.Std.Slice Bool)
    (len : names.length = ms.length)
    (computed : ∀ j (hj : j < names.length),
      TycaRust.same_name names[j] key = ok (getElem ms.val j (by rw [len] at hj; exact hj))) :
    TycaRust.name_index ms ⦃ r => FirstAt names.length
      (fun j => (names[j]?.map (·.val)) = some key.val) r ⦄ := by
  have point (j : Nat) (hj : j < names.length) :
      ms.val[j]? = some true ↔ names[j]?.map (·.val) = some key.val := by
    have h := same_name_refines names[j] key
    rw [computed j hj,WP.spec_ok] at h
    have jm : j < ms.val.length := by rw [len] at hj; exact hj
    simpa [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem jm] using h
  step with name_index_refines as ⟨r,h⟩
  cases r with
  | none => exact fun j hj eq => h j (by omega) ((point j hj).mpr eq)
  | some i =>
    obtain ⟨lt,yes,no⟩ := h
    exact ⟨by omega,(point _ (by omega)).mp yes,fun j hj eq => no j hj ((point j (by omega)).mpr eq)⟩

def Room (n : Nat) (xs : Aeneas.Std.Slice Usize) (j : Nat) : Prop :=
  xs.length ≤ n ∧ j < xs.length ∧ ∃ x, xs.val[j]? = some x ∧ x.val < n-xs.length+j

/-- Reverse traversal chooses the rightmost index that leaves room for
    the entire suffix. This also covers zero-length and oversized selections. -/
theorem combination_pivot_refines (n : Usize) (xs : Aeneas.Std.Slice Usize) :
    TycaRust.combination_pivot n xs ⦃ r =>
      match r with
      | none => ∀ j, ¬ Room n.val xs j
      | some p => Room n.val xs p.val ∧ ∀ j, p.val < j → ¬ Room n.val xs j ⦄ := by
  simp only [TycaRust.combination_pivot]
  split
  · rw [WP.spec_ok]
    exact fun _ h => (Nat.not_le_of_lt (by scalar_tac)) h.1
  have size : xs.length ≤ n.val := by scalar_tac
  unfold TycaRust.combination_pivot_loop
  apply loop.spec_decr_nat (fun j => j.val)
    (fun j => j.val ≤ xs.length ∧ ∀ l, j.val ≤ l → ¬ Room n.val xs l)
  · rintro j ⟨bound,later⟩
    simp only [TycaRust.combination_pivot_loop.body]
    split
    · have nz : 0 < j.val := by scalar_tac
      step as ⟨i,hi⟩
      have lt : i.val < xs.val.length := by scalar_tac
      step as ⟨x,hx⟩
      have at_i : xs.val[i.val]? = some x := by simp [hx]
      step
      step
      split
      · rw [WP.spec_ok]
        exact ⟨⟨size,lt,x,at_i,by scalar_tac⟩,fun l hl => later l (by omega)⟩
      · rw [WP.spec_ok]
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        intro l hl h
        by_cases same : l = i.val
        · subst l
          obtain ⟨_,_,y,eq,room⟩ := h
          rw [at_i] at eq
          cases eq
          scalar_tac
        exact later l (by omega) h
    · rw [WP.spec_ok]
      exact fun l => later l (by scalar_tac)
  · refine ⟨by scalar_tac,?_⟩
    intro l hl h
    have := h.2.1
    scalar_tac

#print axioms charge_refines
#print axioms same_name_refines
#print axioms name_index_refines
#print axioms lookup
#print axioms combination_pivot_refines
end TycaProof
