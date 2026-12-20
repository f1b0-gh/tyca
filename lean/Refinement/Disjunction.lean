import Refinement.Enumeration

open Aeneas Std Result Assignments
namespace TycaProof
set_option maxHeartbeats 2000000

abbrev Patterns := Aeneas.Std.Slice (U64 × U64)

def Dnf (rule : Patterns) (bits : Nat) : Prop :=
  ∃ i < rule.length, ∃ t, rule.val[i]? = some t ∧ bits &&& t.1.val = t.2.val

theorem satisfies_refines (rule : Patterns) (bits : U64) :
    TycaRust.satisfies rule bits ⦃ r => (r = true ↔ Dnf rule bits.val) ⦄ := by
  unfold TycaRust.satisfies TycaRust.satisfies_loop
  apply loop.spec_decr_nat (fun i => rule.length - i.val)
    (fun i => i.val ≤ rule.length ∧
      ∀ j < i.val, ∀ t, rule.val[j]? = some t → bits.val &&& t.1.val ≠ t.2.val)
  · rintro i ⟨le,prior⟩
    simp only [TycaRust.satisfies_loop.body]
    split
    · have hix : i.val < rule.val.length := by scalar_tac
      step as ⟨pair,hp⟩
      obtain ⟨m,y⟩ := pair
      have elem : rule.val[i.val]? = some (m,y) := by simp [hp]
      step
      split
      · simp only [WP.spec_ok, true_iff]
        exact ⟨_,hix,_,elem,by dsimp; scalar_tac⟩
      · step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        intro k hk t ht
        by_cases eq : k = i.val
        · rw [eq,elem] at ht
          cases ht
          dsimp
          scalar_tac
        · exact prior k (by scalar_tac) t ht
    · simp only [WP.spec_ok, Bool.false_eq_true,false_iff]
      rintro ⟨j,hj,t,ht,h⟩
      exact prior j (by scalar_tac) t ht h
  · simp

#print axioms satisfies_refines
/-- A missing representative certifies the opposite value everywhere. -/
def Witness (rule : Patterns) (fixed free : Nat) (truth : Bool) : Option U64 → Prop
  | none => ∀ x, allowed free x → ((!truth) = true ↔ Dnf rule (fixed ||| x))
  | some bits => (∃ x, allowed free x ∧ bits.val = fixed ||| x) ∧
                  (truth = true ↔ Dnf rule bits.val)

def Answer (rule : Patterns) (fixed free fuel : Nat) : Option TycaRust.Alternatives → Prop
  | none => fuel ≤ free
  | some r => r.left.val < fuel ∧ Witness rule fixed free true r.hit ∧
      Witness rule fixed free false r.miss

private theorem deliver {rule : Patterns} {fixed free fuel : Nat} {b : Bool}
    {v left : U64} {other : Option U64}
    (used : left.val < fuel) (a : Witness rule fixed free b (some v))
    (d : Witness rule fixed free (!b) other) :
    TycaRust.representatives b v other left ⦃ r => Answer rule fixed free fuel (some r) ⦄ := by
  cases b <;> simp only [TycaRust.representatives, Bool.false_eq_true, ite_false, ite_true,
    WP.spec_ok,Answer] at *
  · exact ⟨used,d,a⟩
  · exact ⟨used,a,d⟩

private def Seen (rule : Patterns) (fixed free : Nat) (b : Bool) (last : Nat) :=
  ∀ x, allowed free x → last ≤ x → (b = true ↔ Dnf rule (fixed ||| x))

theorem classify_assignments_refines (rule : Patterns) (fixed free fuel : U64) :
    TycaRust.classify_assignments rule fixed free fuel ⦃ r =>
      Answer rule fixed.val free.val fuel.val r ⦄ := by
  unfold TycaRust.classify_assignments
  split
  · simp only [WP.spec_ok,Answer]
    scalar_tac
  step as ⟨first,hfirst⟩
  apply WP.spec_bind (satisfies_refines rule first)
  intro truth init
  step as ⟨left,hleft⟩
  unfold TycaRust.classify_assignments_loop
  apply loop.spec_decr_nat (fun x => x.1.val)
    (fun x => allowed free.val x.1.val ∧ x.2.val < fuel.val ∧
      fuel.val + x.1.val ≤ free.val + x.2.val + 1 ∧
      Seen rule fixed.val free.val truth x.1.val)
  · rintro ⟨last,remaining⟩ ⟨valid,used,steps,seen⟩
    have current (v : U64) (eq : v.val = fixed.val ||| last.val) :
        Witness rule fixed.val free.val truth (some v) :=
      ⟨⟨last.val,valid,eq⟩,by rw [eq]; exact seen _ valid le_rfl⟩
    simp only [TycaRust.classify_assignments_loop.body]
    apply WP.spec_bind (previous_assignment_refines free last)
    intro o hs
    cases o with
    | none =>
      have hz : last.val = 0 := hs
      simp only
      step as ⟨v,hv⟩
      have all : Witness rule fixed.val free.val (!truth) none := by
        intro x hx
        rw [Bool.not_not]
        exact seen x hx (show last.val ≤ x by omega)
      apply WP.spec_bind (deliver used (current v hv) all)
      intro r hr
      simpa using hr
    | some a =>
      have facts : last.val ≠ 0 ∧ a.val = (last.val - 1) &&& free.val := hs
      have g := greatest valid facts.1
      dsimp only at g
      rw [← facts.2] at g
      obtain ⟨ok,lt,prev⟩ := g
      simp only
      split
      · simp only [WP.spec_ok,Answer]
        scalar_tac
      step as ⟨rest,hrest⟩
      step as ⟨bits,hbits⟩
      apply WP.spec_bind (satisfies_refines rule bits)
      intro b hb
      split
      · step as ⟨v,hv⟩
        have opp : Witness rule fixed.val free.val (!truth) (some bits) := by
          refine ⟨⟨a.val,ok,hbits⟩,?_⟩
          rw [← hb]
          grind
        apply WP.spec_bind (deliver (show rest.val < fuel.val by scalar_tac) (current v hv) opp)
        intro r hr
        simpa using hr
      · simp only [WP.spec_ok]
        refine ⟨ok,by scalar_tac,by scalar_tac,?_,lt⟩
        intro x hx hge
        by_cases les : x < last.val
        · have eq := Nat.le_antisymm (prev x hx les) hge
          rw [eq,← (show bits.val = fixed.val ||| a.val from hbits),← hb]
          grind
        · exact seen _ hx (show last.val ≤ x by omega)
  · refine ⟨by simp [allowed],by scalar_tac,by scalar_tac,?_⟩
    intro x hx hge
    unfold allowed at hx
    have le : x ≤ free.val := by simpa [hx] using
      (Nat.and_le_right (n := x) (m := free.val))
    rw [Nat.le_antisymm le hge,← (show first.val = fixed.val ||| free.val from hfirst)]
    exact init

#print axioms classify_assignments_refines
end TycaProof
