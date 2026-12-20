import TycaRust.Code.Funs

open Aeneas Std Result
namespace TycaProof
set_option maxHeartbeats 2200000
abbrev Edges := List (U64 × I128)

def consistentPrefix (es : Edges) (i : Nat) (x : Int) : Prop :=
  ∀ j < i, ∀ e, es[j]? = some e →
    -(2^80) ≤ e.2.val ∧ e.2.val ≤ 2^80 ∧ x + e.2.val = e.1.val

def solves (es : Edges) (x : Int) := es ≠ [] ∧ consistentPrefix es es.length x

theorem extendBase {es : Edges} {i : Nat} {b v : Int} {t : U64} {n : I128}
    (prior : consistentPrefix es i b) (hi : es[i]? = some (t,n))
    (bl : -(2^80) ≤ n.val) (bh : n.val ≤ 2^80)
    (value : v = (t.val : Int) - n.val) (same : i = 0 ∨ v = b) :
    consistentPrefix es (i+1) v := by
  intro j hj e he
  by_cases eq : j = i
  · subst j
    rw [hi] at he
    cases he
    exact ⟨bl,bh,by dsimp; omega⟩
  · obtain rfl|rfl := same
    · omega
    · exact prior j (by omega) e he

theorem base_unique {es : Edges} {x y : Int} {i : Nat} (hi : 0 < i)
    (a : consistentPrefix es i x) (b : solves es y) : x = y := by
  have hn := List.length_pos_iff.mpr b.1
  have h0 := List.getElem?_eq_getElem hn
  have h1 := (a _ hi _ h0).2.2
  have h2 := (b.2 _ hn _ h0).2.2
  omega

theorem reconstruct_refines (es : Aeneas.Std.Slice (U64 × I128)) :
    TycaRust.reconstruct es ⦃ r =>
      match r with
      | none => ¬ ∃ x, solves es.val x
      | some b => solves es.val b.val ∧ ∀ x, solves es.val x → b.val = x ⦄ := by
  unfold TycaRust.reconstruct TycaRust.reconstruct_loop
  apply loop.spec_decr_nat (fun x => es.length - x.1.val)
    (fun x => x.1.val ≤ es.length ∧ consistentPrefix es.val x.1.val x.2.val)
  · rintro ⟨i,b⟩ ⟨hi,prior⟩
    simp only [TycaRust.reconstruct_loop.body]
    split
    · have hlt : i.val < es.val.length := by scalar_tac
      step as ⟨e,he⟩
      obtain ⟨t,n⟩ := e
      have edge : es.val[i.val]? = some (t,n) := by simp [he]
      have limit : (1#i128 <<< 80#i32) = ok 1208925819614629174706176#i128 := by
        change IScalar.shiftLeft_IScalar 1#i128 80#i32 = _
        simp [IScalar.shiftLeft_IScalar,IScalar.shiftLeft,IScalar.toNat]
        rfl
      rw [limit]
      simp only [bind_ok]
      step
      split
      · simp only [WP.spec_ok]
        rintro ⟨x,hx⟩
        have := hx.2 _ hlt _ edge
        scalar_tac
      split
      · simp only [WP.spec_ok]
        rintro ⟨x,hx⟩
        have := hx.2 _ hlt _ edge
        scalar_tac
      step with UScalar.hcast_inBounds_spec
      step as ⟨v,hv⟩
      have extend : i.val = 0 ∨ v.val = b.val → consistentPrefix es.val (i.val+1) v.val := by
        apply extendBase prior edge <;> scalar_tac
      split
      · split
        · simp only [WP.spec_ok]
          rintro ⟨x,hx⟩
          have eq := base_unique (by scalar_tac) prior hx
          have := hx.2 _ hlt _ edge
          scalar_tac
        · step
          have := extend (by scalar_tac)
          simp_all
          scalar_tac
      · step
        have := extend (by scalar_tac)
        simp_all
        scalar_tac
    · have eq : i.val = es.val.length := by scalar_tac
      rw [eq] at prior
      split
      · have : es.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
        simp [this,solves]
      · have h : 0 < es.val.length := by scalar_tac
        exact WP.spec_ok _ |>.mpr ⟨⟨List.length_pos_iff.mp h,prior⟩,
          fun x hx => base_unique h prior hx⟩
  · simp [consistentPrefix]

#print axioms reconstruct_refines
end TycaProof
