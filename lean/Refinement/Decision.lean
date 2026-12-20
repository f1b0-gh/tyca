import Refinement.Inference
import Refinement.Score

/-! Composition at the boundary between the two systems. The Rust operation
    takes integer counts, runs both comparisons and emits the DTYCA decision. -/
open Aeneas Std Result Analysis
namespace TycaProof
set_option maxHeartbeats 1500000

def represents (pair : U64 × U64) (c : Nat × Nat) : Prop :=
  (pair.1.val,pair.2.val) = c

theorem comparison_exact {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    {t : Rule} {w : List Contribution} (hw : feasible (choices rs t) w)
    (k : U64) (hk : 0 < k.val) (bound : k.val ≤ (supportRange (choices rs t)).1)
    (p q : U32) (hp : p.val ≤ q.val) (hq : 0 < q.val)
    (a b : U64) (enc : represents (a,b) (consistencyCounts w)) (test : Bool)
    (meets : test = true ↔ accepted a.val b.val p.val q.val) :
    test = passes p.val q.val k.val (consistencyCounts w) := by
  obtain ⟨fs,_,eq⟩ := realised_counts he hw
  have num := counts_bounded fs t
  rw [eq] at num
  have den := Nat.le_trans bound (support_bounds hw).1
  change (a.val,b.val) = _ at enc
  rw [← enc] at num den ⊢
  apply Bool.eq_iff_iff.mpr
  simpa [accepted,passes,hp,den,num, Nat.ne_of_gt hq,Nat.ne_of_gt (Nat.lt_of_lt_of_le hk den)]
    using meets

/-- Given the two attained count pairs and the support range, the actual Rust
    comparisons and verdict implement universal and existential quantification
    over all binary datasets that preserve the observations. -/
theorem assess_datasets {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    (t : Rule) (l h k : U64) (p q : U32)
    (hk : 0 < k.val) (hp : p.val ≤ q.val) (hq : 0 < q.val)
    (range : supportRange (choices rs t) = (l.val,h.val)) (supported : k.val ≤ l.val)
    (a b c d : U64)
    (lo : represents (a,b) (endpoint (choices rs t) low))
    (hi : represents (c,d) (endpoint (choices rs t) high)) :
    TycaRust.assess_bounds true (l,h) k (a,b) (c,d) (p,q) ⦃ r =>
      (r.val = 3 ↔ DTYCA.Warrants (binaryClaim rs t p.val q.val k.val) .proved) ∧
      (r.val = 4 ↔ DTYCA.Warrants (binaryClaim rs t p.val q.val k.val) .refuted) ∧
      (r.val = 5 ↔ DTYCA.Warrants (binaryClaim rs t p.val q.val k.val) .underdetermined) ⦄ := by
  obtain ⟨hl,hh⟩ := attained _ (choices_nonempty he t)
  have bound : k.val ≤ (supportRange (choices rs t)).1 := by rw [range]; exact supported
  unfold TycaRust.assess_bounds
  step with meets_refines as ⟨x,hx⟩
  step with meets_refines as ⟨y,hy⟩
  rw [comparison_exact he hl k hk bound p q hp hq a b lo x hx,
      comparison_exact he hh k hk bound p q hp hq c d hi y hy]
  exact classify_datasets he t p.val q.val hp l h k range supported

/-- With inadequate support, neither endpoint comparison can create a verdict. -/
theorem assess_support {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    (t : Rule) (l h k : U64) (p q : U32)
    (range : supportRange (choices rs t) = (l.val,h.val)) (a b c d : U64) :
    TycaRust.assess_bounds true (l,h) k (a,b) (c,d) (p,q) ⦃ r =>
      (r.val = 1 ↔ ∀ fs, Compatible rs fs → (counts fs t).2 < k.val) ∧
      (r.val = 2 ↔ (∃ fs, Compatible rs fs ∧ (counts fs t).2 < k.val) ∧
        (∃ fs, Compatible rs fs ∧ k.val ≤ (counts fs t).2)) ⦄ := by
  unfold TycaRust.assess_bounds
  step with meets_refines as ⟨x,_⟩
  step with meets_refines as ⟨y,_⟩
  exact diagnose_support he t l h k range x y

#print axioms assess_datasets
#print axioms assess_support
end TycaProof
