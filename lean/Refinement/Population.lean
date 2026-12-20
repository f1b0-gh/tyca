import Refinement.Score
import Analysis

/-! Composition for TYCA's complete-case score. Both masks refer to the
    same ordered field, including the outcome, even after deleting a literal. -/
open Aeneas Std Result Analysis
namespace TycaProof

private theorem hit_cons (x y : Bool) (a b : List Bool) (n : Nat) :
    hitCount (x::a) (y::b) (n+1) =
      hitCount a b n + if x = true ∧ y = true then 1 else 0 := by
  induction n with
  | zero => simp [hitCount]
  | succ n ih =>
    rw [hitCount,ih,hitCount]
    simp only [List.getElem?_cons_succ]
    omega

private theorem hit_filter (rs : List Row) (t : Rule) :
    hitCount (rs.map (matchesRule t)) (rs.map (·.y == 1)) rs.length =
      (positive (rs.filter (matchesRule t))).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.length_cons,hit_cons,ih]
    by_cases hm : matchesRule t r = true <;>
      by_cases hy : r.y = 1 <;> simp [positive,hm,hy]

/-- The shared numerator agrees with direct counting on the observed field.
    The second mask also determines the coverage denominator. -/
theorem population_counts (rs : List Row) (t : Rule) (a b : Aeneas.Std.Slice Bool)
    (ma : a.val = (scored rs).map (matchesRule t))
    (mb : b.val = (scored rs).map (·.y == 1)) :
    TycaRust.intersection_count a b ⦃ r =>
      match r with
      | none => False
      | some v => v.val = (counts rs t).1 ∧
        (a.val.filter id).length = (counts rs t).2 ∧
        (b.val.filter id).length = (positive (scored rs)).length ⦄ := by
  apply WP.spec_mono (intersection_refines a b)
  intro r h
  have ha : a.length = (scored rs).length := by
    change a.val.length = _
    simp [ma]
  have hb : b.length = (scored rs).length := by
    change b.val.length = _
    simp [mb]
  cases r with
  | none => exact (h (ha.trans hb.symm)).elim
  | some v =>
    refine ⟨?_,?_,?_⟩
    · rw [h.2,ha,ma,mb,hit_filter]
      rfl
    · simp [ma,List.filter_map,counts,matched]
    · simp [mb,List.filter_map,positive]

/-- The score is defined exactly when support is sufficient. When defined,
    the extracted inclusive comparison agrees with the field-level test. -/
theorem score_for_rule (rs : List Row) (t : Rule) (hits support : U64)
    (p q : U32) (k : U64) (hp : p.val ≤ q.val) (hq : 0 < q.val)
    (hk : 0 < k.val) (hh : hits.val = (counts rs t).1)
    (hs : support.val = (counts rs t).2) :
    TycaRust.meets hits support p q ⦃ ok =>
      (k.val ≤ support.val ∧ ok = true ↔ passes p.val q.val k.val (counts rs t) = true) ⦄ := by
  apply WP.spec_mono (meets_refines hits support p q)
  intro ok eq
  have le : (counts rs t).1 ≤ (counts rs t).2 := List.length_filter_le _ _
  rw [eq,accepted,hh,hs]
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.2.2.2.2⟩,
    fun h => ⟨h.1,Nat.ne_of_gt (hk.trans_le h.1),le,Nat.ne_of_gt hq,hp,h.2⟩⟩

#print axioms population_counts
#print axioms score_for_rule
end TycaProof
