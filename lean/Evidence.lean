import Completions
import Warrant

/-! Evidence can become more precise without changing the research question.
    The worked example compares two question languages on the same data. -/
namespace Analysis
open Contribution

def binaryClaim (rs : List Row) (t : Rule) (p q k : Nat) :
    DTYCA.Claim { fs // Compatible rs fs } :=
  ⟨True, fun _ fs => passes p q k (counts fs.val t) = true⟩

/-- Only new evidence compatible with the original field is a refinement.
    An inconsistent update is rejected by the supplied witness. -/
theorem preserve_decision {rs ss : List Row} (t : Rule) (p q k : Nat)
    (sub : ∀ fs, Compatible ss fs → Compatible rs fs)
    (consistent : ∃ fs, Compatible ss fs)
    (supported : ∀ fs, Compatible rs fs → k ≤ (counts fs t).2)
    (v : DTYCA.Verdict) (decisive : v = .proved ∨ v = .refuted)
    (before : DTYCA.Warrants (binaryClaim rs t p q k) v) :
    (∀ fs, Compatible ss fs → k ≤ (counts fs t).2) ∧
    DTYCA.Warrants (binaryClaim ss t p q k) v ∧
    ∀ u, DTYCA.Warrants (binaryClaim ss t p q k) u → u = v := by
  refine ⟨fun fs h => supported fs (sub fs h), ?_⟩
  have after : DTYCA.Warrants (binaryClaim ss t p q k) v := by
    rcases decisive with rfl | rfl <;>
      exact ⟨trivial, fun fs => before.choose_spec ⟨fs.val, sub _ fs.property⟩⟩
  obtain ⟨fs,h⟩ := consistent
  obtain ⟨_,_,unique⟩ := DTYCA.unique_verdict (binaryClaim ss t p q k) ⟨fs,h⟩
  exact ⟨after, fun u hu => (unique u hu).trans (unique v after).symm⟩

def combinations : Choices → List (List Contribution)
  | [] => [[]]
  | d::ds => d.flatMap fun a => (combinations ds).map (a :: ·)

theorem combinations_iff {xs : Choices} {w : List Contribution} :
    w ∈ combinations xs ↔ feasible xs w := by
  induction xs generalizing w with
  | nil =>
    simp [combinations]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons d ds ih =>
    simp only [combinations,List.mem_flatMap,List.mem_map,ih]
    constructor
    · rintro ⟨_,ha,_,hb,rfl⟩; exact .cons ha hb
    · intro h; cases h with
      | cons ha hb => exact ⟨_,ha,_,hb,rfl⟩

def possibilities (rs : List Row) (t : Rule) :=
  (combinations (choices rs t)).map consistencyCounts

theorem possibilities_iff {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    (t : Rule) (c : Nat × Nat) :
    c ∈ possibilities rs t ↔ ∃ fs, Compatible rs fs ∧ counts fs t = c := by
  simp only [possibilities,List.mem_map,combinations_iff]
  constructor
  · rintro ⟨w,hw,rfl⟩; exact realised_counts he hw
  · rintro ⟨fs,hf,rfl⟩
    exact ⟨_,(feasible_iff he t _).mpr ⟨_,hf,rfl⟩,counts_eq hf t⟩

namespace Study
def field : List Row :=
  [⟨1,[1,1],1⟩,⟨2,[1,1],1⟩,⟨3,[1,1],1⟩,⟨4,[1,1],2⟩,⟨5,[1,1],2⟩]
def rule : Rule := [[2,2]]
def evaluate := finding rule 3 4 1 true

theorem attainable_scores (c : Nat × Nat) :
    (∃ fs, Compatible field fs ∧ counts fs rule = c) ↔
    c = (3,5) ∨ c = (4,5) ∨ c = (5,5) := by
  have he : ∀ r ∈ field, eligible r = true := by decide
  rw [← possibilities_iff he]
  have h : possibilities field rule = [(3,5),(4,5),(4,5),(5,5)] := by decide
  rw [h]; simp

/-- One threshold question on all five successes is sufficient and a
    constant answer cannot work. Equivalently ask if either new case succeeds. -/
theorem one_aggregate :
    (∀ fs, Compatible field fs →
      (passes 3 4 1 (counts fs rule) = true ↔ 4 ≤ (counts fs rule).1)) ∧
    ¬ ∃ b, ∀ fs, Compatible field fs → passes 3 4 1 (counts fs rule) = b := by
  constructor
  · intro fs hf
    rcases (attainable_scores _).mp ⟨_,hf,rfl⟩ with e|e|e <;> rw [e] <;> decide
  · rintro ⟨b,hb⟩
    obtain ⟨x,hx,ex⟩ := (attainable_scores (3,5)).mpr (by decide)
    obtain ⟨y,hy,ey⟩ := (attainable_scores (5,5)).mpr (by decide)
    have h := (hb _ hx).trans (hb _ hy).symm
    rw [ex,ey] at h
    contradiction

theorem two_individual :
    Solvable evaluate 2 field ∧ ∀ n < 2, ¬ Solvable evaluate n field :=
  minimum_questions evaluate 2 field (by decide) (by intro; decide)

end Study
#print axioms preserve_decision
#print axioms Study.attainable_scores
#print axioms Study.one_aggregate
#print axioms Study.two_individual
end Analysis
