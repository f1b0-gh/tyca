import TycaRust.Code.Funs
import EdgeCheck

open Aeneas Std Result EdgeCheck
namespace TycaProof
set_option maxHeartbeats 3200000

def offsets (base : Aeneas.Std.Slice I128) := base.val.map (·.val)
def released (edges : Aeneas.Std.Slice U64) := edges.val.map (fun x => (x.val : Int))

private theorem sum_checked (x y : I128) (t : U64) :
    TycaRust.edge_sum x y t ⦃ b => (b = true ↔
      safe x.val ∧ safe y.val ∧ x.val + y.val = (t.val : Int)) ⦄ := by
  unfold TycaRust.edge_sum safe
  have limit : (1#i128 <<< 80#i32) = ok 1208925819614629174706176#i128 := by
    change IScalar.shiftLeft_IScalar 1#i128 80#i32 = _
    simp [IScalar.shiftLeft_IScalar,IScalar.shiftLeft,IScalar.toNat]
    rfl
  rw [limit]
  simp only [bind_ok]
  step
  split
  · simp only [WP.spec_ok,Bool.false_eq_true,false_iff]; scalar_tac
  split
  · simp only [WP.spec_ok,Bool.false_eq_true,false_iff]; scalar_tac
  split
  · simp only [WP.spec_ok,Bool.false_eq_true,false_iff]; scalar_tac
  split
  · simp only [WP.spec_ok,Bool.false_eq_true,false_iff]; scalar_tac
  step
  step with UScalar.hcast_inBounds_spec
  simp only [decide_eq_true_eq]
  scalar_tac

private theorem neighbours (base : Aeneas.Std.Slice I128) (edges : Aeneas.Std.Slice U64)
    (i pos : Usize) (hi : i.val < base.length) (hp : pos.val ≤ edges.length) :
    TycaRust.check_neighbours base edges i pos ⦃ r =>
      match r with
      | none => prior (offsets base) (i.val+1) ≠ consumed (released edges) pos.val
      | some next => next.val ≤ edges.length ∧
        (prior (offsets base) (i.val+1) = consumed (released edges) pos.val ↔
         prior (offsets base) i.val = consumed (released edges) next.val) ⦄ := by
  unfold TycaRust.check_neighbours
  step as ⟨first,hfirst⟩
  unfold TycaRust.check_neighbours_loop
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.1.val ≤ edges.length ∧
      (prior (offsets base) (i.val+1) = consumed (released edges) pos.val ↔
       state (offsets base) (released edges) i.val x.2.val x.1.val))
  · rintro ⟨k,s⟩ ⟨hk,inv⟩
    dsimp only at hk inv
    simp only [TycaRust.check_neighbours_loop.body]
    split
    · have nz : s.val ≠ 0 := by scalar_tac
      step
      split
      · have unset : i.val &&& s.val = 0 := by scalar_tac
        step as ⟨j,hj⟩
        have index : j.val = i.val ||| s.val := by scalar_tac
        split
        · rw [WP.spec_ok]
          apply mt inv.mp
          apply missing nz unset
          · simp [released]; exact hk
          · rw [← index]; simp [offsets]; scalar_tac
        split
        · rw [WP.spec_ok]
          apply mt inv.mp
          rw [show k.val = 0 by scalar_tac]
          exact out _ _ nz unset
        step as ⟨a,ha⟩
        have ka : k.val = a.val + 1 := by scalar_tac
        have hia : a.val < edges.val.length := by exact (show a.val < edges.length by omega)
        have hii : i.val < base.val.length := hi
        clear ha
        have hij : j.val < base.val.length := by scalar_tac
        step as ⟨left,hl⟩
        step as ⟨right,hr⟩
        step as ⟨total,ht⟩
        have ev : (released edges)[a.val]? = some (total.val : Int) := by
          simp [released,ht,List.getElem?_eq_getElem hia]
        have eq := inv.trans (ka ▸ compareLast (offsets base) _ nz unset ev)
        rw [← index] at eq
        have cond : expected (offsets base) i.val j.val = some (total.val : Int) ↔
            safe left.val ∧ safe right.val ∧ left.val + right.val = (total.val : Int) := by
          simp [expected,offsets,List.getElem?_eq_getElem hii,List.getElem?_eq_getElem hij,
            hl,hr,guard,Option.bind_eq_some_iff,and_assoc]
        apply WP.spec_bind (sum_checked left right total)
        intro b hb
        rw [cond,← hb] at eq
        split
        · step as ⟨next,hnext⟩
          refine ⟨by omega,?_,by omega⟩
          rename_i hbTrue
          simpa only [hnext,hbTrue,and_true] using eq
        · rw [WP.spec_ok]
          exact fun h => by have := (eq.mp h).2; contradiction
      · have setBit : i.val &&& s.val ≠ 0 := by scalar_tac
        step as ⟨next,hnext⟩
        refine ⟨hk,?_,by scalar_tac⟩
        rw [hnext]
        exact inv.trans (EdgeCheck.skip _ _ _ nz setBit)
    · rw [WP.spec_ok]
      rw [show s.val = 0 by scalar_tac] at inv
      exact ⟨hk,inv.trans (finish _ _ _ _)⟩
  · refine ⟨hp,?_⟩
    dsimp only
    rw [start]
    have eq : first.val = (offsets base).length / 2 := by simp [offsets]; scalar_tac
    rw [eq]

theorem edges_agree_refines (base : Aeneas.Std.Slice I128) (edges : Aeneas.Std.Slice U64) :
    TycaRust.edges_agree base edges ⦃ r => (r = true ↔
      prior (offsets base) base.length = consumed (released edges) edges.length) ⦄ := by
  unfold TycaRust.edges_agree TycaRust.edges_agree_loop
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.1.val ≤ edges.length ∧ x.2.val ≤ base.length ∧
      (prior (offsets base) base.length = consumed (released edges) edges.length ↔
       prior (offsets base) x.2.val = consumed (released edges) x.1.val))
  · rintro ⟨pos,i⟩ ⟨hp,hi,inv⟩
    dsimp only at hp hi inv
    simp only [TycaRust.edges_agree_loop.body]
    split
    · step as ⟨j,hj⟩
      have eq : i.val = j.val + 1 := by scalar_tac
      rw [eq] at inv
      apply WP.spec_bind (neighbours base edges j pos (by omega) hp)
      intro o h
      cases o with
      | none =>
        simp only [WP.spec_ok,Bool.false_eq_true,false_iff]
        exact mt inv.mp h
      | some next =>
        simp only [WP.spec_ok] at *
        exact ⟨h.1,by omega,inv.trans h.2,by omega⟩
    · rw [WP.spec_ok]
      rw [show i.val = 0 by scalar_tac] at inv
      rw [inv,empty_iff (by simp [released]; exact hp)]
      scalar_tac
  · exact ⟨le_rfl,le_rfl,Iff.rfl⟩

/-- The postcondition uses only the flat release, its dimension, and
    the pivot. It makes no indexing assumption about reconstruction. -/
theorem checked_parameters (base : Aeneas.Std.Slice I128) (edges : Aeneas.Std.Slice U64)
    {n : Nat} (size : base.length = 2^n)
    (zero : Refit.readCounts (offsets base) (2^n - 1) = 0) :
    TycaRust.edges_agree base edges ⦃ r => r = true → ∀ g,
      Refit.totals n g = released edges ↔ ∃ z, ∀ i,
        g (Refit.vertex n i) = Refit.atCount
          (Refit.readCounts (offsets base) (Refit.vertex n i)) (Refit.up n i) z ⦄ := by
  apply WP.spec_mono (edges_agree_refines base edges)
  intro r h ok g
  have hit := h.mp ok
  have same := EdgeCheck.accepted (base := offsets base) (edges := released edges)
    (n := n) (by simp [offsets]; exact size) (by simpa [offsets,released] using hit)
  rw [← same,eq_comm]
  exact Refit.wire_iff n _ g zero

#print axioms edges_agree_refines
#print axioms checked_parameters
end TycaProof
