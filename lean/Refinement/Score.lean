import TycaRust.Code.Funs

open Aeneas Std Result
namespace TycaProof
set_option maxHeartbeats 1500000

def domainStatus (count regime : Nat) : Nat :=
  if regime > 2 then 255 else if count = 0 then 1 else if regime = 2 then 2 else 0

theorem status_code_refines (count : U32) (regime : U8) :
    TycaRust.status_code count regime ⦃ r => r.val = domainStatus count.val regime.val ⦄ := by
  unfold TycaRust.status_code domainStatus
  split_ifs <;> simp_all

def accepted (hits support p q : Nat) : Prop :=
  support ≠ 0 ∧ hits ≤ support ∧ q ≠ 0 ∧ p ≤ q ∧ support * p ≤ hits * q

theorem meets_refines (hits support : U64) (p q : U32) :
    TycaRust.meets hits support p q ⦃ r =>
      (r = true ↔ accepted hits.val support.val p.val q.val) ⦄ := by
  unfold TycaRust.meets accepted
  split
  · split
    · split
      · split
        · step
          step
          step
          step
          step
          step
          simp_all
        · simp_all
      · simp_all
    · simp_all
  · simp_all

def hitCount (a b : List Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => hitCount a b i + if a[i]? = some true ∧ b[i]? = some true then 1 else 0

theorem count_loop (a b : Aeneas.Std.Slice Bool) (n : Usize)
    (ha : a.length = n.val) (hb : b.length = n.val) :
    TycaRust.intersection_count_loop a b n 0#usize 0#usize ⦃ out =>
      out.val = hitCount a.val b.val n.val ⦄ := by
  unfold TycaRust.intersection_count_loop
  apply loop.spec_decr_nat (fun x => n.val - x.1.val)
    (fun x => x.1.val ≤ n.val ∧ x.2.val ≤ x.1.val ∧
       x.2.val = hitCount a.val b.val x.1.val)
  · rintro ⟨i,c⟩ ⟨hi,hc,inv⟩
    simp only [TycaRust.intersection_count_loop.body] at *
    split
    · have hia : i.val < a.val.length := by scalar_tac
      have hib : i.val < b.val.length := by scalar_tac
      step as ⟨av, hav⟩
      split
      · simp
        step as ⟨bv, hbv⟩
        split
        · step
          step
          simp_all [hitCount]
          scalar_tac
        · simp
          step
          simp_all [hitCount]
          scalar_tac
      · simp
        step
        simp_all [hitCount]
        scalar_tac
    · simp
      grind
  · simp [hitCount]

theorem intersection_refines (a b : Aeneas.Std.Slice Bool) :
    TycaRust.intersection_count a b ⦃ out =>
      match out with
      | none => a.length ≠ b.length
      | some x => a.length = b.length ∧ x.val = hitCount a.val b.val a.length ⦄ := by
  unfold TycaRust.intersection_count
  simp
  split
  · step with count_loop
    simp_all
  · simp; grind
#print axioms status_code_refines
#print axioms meets_refines
#print axioms intersection_refines
end TycaProof
