import TycaRust.Code.Funs
import Evidence

open Aeneas Std Result
namespace TycaProof
set_option maxHeartbeats 2000000

def maximumCode (xs : List U8) : Nat → Nat
  | 0 => 0
  | i+1 => max (maximumCode xs i) ((xs[i]?.map (·.val)).getD 0)

theorem field_code_refines (xs : Aeneas.Std.Slice U8) :
    TycaRust.field_code xs ⦃ r => r.val = maximumCode xs.val xs.length ⦄ := by
  unfold TycaRust.field_code TycaRust.field_code_loop
  apply loop.spec_decr_nat (fun x => xs.length - x.1.val)
    (fun x => x.1.val ≤ xs.length ∧ x.2.val = maximumCode xs.val x.1.val)
  · rintro ⟨i,s⟩ ⟨hi,hs⟩
    simp only [TycaRust.field_code_loop.body] at *
    split
    · have hix : i.val < xs.val.length := by scalar_tac
      step as ⟨v,hv⟩
      split <;> simp <;> step <;> simp_all [maximumCode] <;> scalar_tac
    · simp
      grind
  · simp [maximumCode]

theorem maximum_iff (xs : List U8) (i k : Nat) :
    maximumCode xs i ≤ k ↔ ∀ j < i, ∀ v, xs[j]? = some v → v.val ≤ k := by
  induction i with
  | zero => simp [maximumCode]
  | succ i ih =>
    rw [maximumCode, _root_.max_le_iff, ih]
    constructor
    · rintro ⟨prior,last⟩ j hj v hv
      by_cases h : j = i
      · subst j
        simpa [hv] using last
      · exact prior j (by omega) v hv
    · intro h
      refine ⟨fun j hj => h j (by omega), ?_⟩
      cases he : xs[i]? with
      | none => simp
      | some v => simpa using h i (by omega) v he

theorem minimal_loop (xs : Aeneas.Std.Slice Bool) :
    TycaRust.minimal_loop xs 0#usize ⦃ b =>
      (b = true ↔ ∀ j < xs.length, xs.val[j]? ≠ some true) ⦄ := by
  unfold TycaRust.minimal_loop
  apply loop.spec_decr_nat (fun i => xs.length - i.val)
    (fun i => i.val ≤ xs.length ∧ ∀ j < i.val, xs.val[j]? ≠ some true)
  · intro i inv
    simp only [TycaRust.minimal_loop.body]
    split
    · have hix : i.val < xs.val.length := by scalar_tac
      step as ⟨v,hv⟩
      split
      · simp_all
        grind
      · step
        simp_all
        grind
    · simp
      grind
  · simp

theorem minimal_refines (p : Bool) (xs : Aeneas.Std.Slice Bool) :
    TycaRust.minimal p xs ⦃ b =>
      (b = true ↔ p = true ∧ ∀ j < xs.length, xs.val[j]? ≠ some true) ⦄ := by
  unfold TycaRust.minimal
  cases p <;> simp
  exact minimal_loop xs

theorem fuzzy_mass_refines (x y w : U32) :
    TycaRust.fuzzy_mass x y w ⦃ r =>
      r.1.val = w.val * min x.val y.val ∧ r.2.1.val = w.val * x.val ∧
      r.2.2.val = w.val * y.val ⦄ := by
  unfold TycaRust.fuzzy_mass
  split <;> simp
  all_goals repeat' step
  all_goals simp_all [min_def]
  grind

def classify (applies : Bool) (lo hi minimum : Nat) (low high : Bool) : Nat :=
  if !applies then 0 else if hi < minimum then 1 else if lo < minimum then 2
  else if low then 3 else if high then 5 else 4

theorem decision_refines (a : Bool) (l h k : U64) (x y : Bool) :
    TycaRust.decision_code a l h k x y ⦃ c =>
      c.val = classify a l.val h.val k.val x y ⦄ := by
  unfold TycaRust.decision_code classify
  cases a <;> simp
  split_ifs <;> simp_all

/-- Attainment supplies actual opposite witnesses for the open case. -/
theorem classify_iff_warrants {W : Type} (P : W → Prop) (low high : W)
    (a b : Bool) (l h k : Nat) (hk : k ≤ l) (lh : l ≤ h)
    (hl : a = true ↔ P low) (hh : b = true ↔ P high)
    (lower : ∀ w, P low → P w) (upper : ∀ w, P w → P high) :
    let q : DTYCA.Claim W := ⟨True, fun _ => P⟩
    let c := classify true l h k a b
    (c = 3 ↔ DTYCA.Warrants q .proved) ∧
    (c = 4 ↔ DTYCA.Warrants q .refuted) ∧
    (c = 5 ↔ DTYCA.Warrants q .underdetermined) := by
  have hw : Nonempty W := ⟨low⟩
  have kh := Nat.le_trans hk lh
  simp [classify, Nat.not_lt.mpr hk, Nat.not_lt.mpr kh, DTYCA.Warrants]
  cases a <;> cases b <;> simp_all
  grind

#print axioms field_code_refines
#print axioms maximum_iff
#print axioms minimal_refines
#print axioms fuzzy_mass_refines
#print axioms decision_refines
#print axioms classify_iff_warrants

open Analysis
/-- Each world assigns an admissible contribution to each observation. -/
def observationClaim (xs : Choices) (p q : Nat) :
    DTYCA.Claim { w // feasible xs w } :=
  ⟨True, fun _ w => 0 ≤ total p q w.val⟩

/-- Compose the extracted decision with the extremal worlds. Applicability
    and a universal support bound are explicit premises of this branch. -/
theorem classify_observations (xs : Choices) (p q : Nat) (hp : p ≤ q)
    (hne : ∀ d ∈ xs, d ≠ []) (l h k : U64)
    (range : supportRange xs = (l.val,h.val)) (hk : k.val ≤ l.val) :
    TycaRust.decision_code true l h k
      (decide (0 ≤ total p q (xs.map low)))
      (decide (0 ≤ total p q (xs.map high))) ⦃ r =>
        (r.val = 3 ↔ DTYCA.Warrants (observationClaim xs p q) .proved) ∧
        (r.val = 4 ↔ DTYCA.Warrants (observationClaim xs p q) .refuted) ∧
        (r.val = 5 ↔ DTYCA.Warrants (observationClaim xs p q) .underdetermined) ⦄ := by
  obtain ⟨hl,hh⟩ := attained xs hne
  have bounds := support_bounds hl
  rw [range] at bounds
  have lh : l.val ≤ h.val := Nat.le_trans bounds.1 bounds.2
  step with decision_refines as ⟨r,hr⟩
  let W := { w // feasible xs w }
  let P := fun (w : W) => 0 ≤ total p q w.val
  have th := classify_iff_warrants P ⟨_,hl⟩ ⟨_,hh⟩
    (decide (0 ≤ total p q (xs.map low))) (decide (0 ≤ total p q (xs.map high)))
    l.val h.val k.val hk lh (by simp [P]) (by simp [P])
    (fun w h => Int.le_trans h (sharp hp w.property).1)
    (fun w h => Int.le_trans h (sharp hp w.property).2)
  rw [hr]
  exact th
#print axioms classify_observations


/-- Classify a claim on actual binary completions of a fixed eligible field.
    The two input comparisons are computed on the mathematical endpoints.
    No abstract assumption about the existence of worlds remains. -/
theorem classify_datasets {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    (t : Rule) (p q : Nat) (hp : p ≤ q) (l h k : U64)
    (range : supportRange (choices rs t) = (l.val,h.val)) (hk : k.val ≤ l.val) :
    TycaRust.decision_code true l h k
      (passes p q k.val (endpoint (choices rs t) low))
      (passes p q k.val (endpoint (choices rs t) high)) ⦃ r =>
        (r.val = 3 ↔ DTYCA.Warrants (binaryClaim rs t p q k.val) .proved) ∧
        (r.val = 4 ↔ DTYCA.Warrants (binaryClaim rs t p q k.val) .refuted) ∧
        (r.val = 5 ↔ DTYCA.Warrants (binaryClaim rs t p q k.val) .underdetermined) ⦄ := by
  obtain ⟨hl,hh⟩ := attained _ (choices_nonempty he t)
  obtain ⟨u,hu,eu⟩ := (feasible_iff he t _).mp hl
  obtain ⟨v,hv,ev⟩ := (feasible_iff he t _).mp hh
  have lowerBound : k.val ≤ (supportRange (choices rs t)).1 := by rw [range]; exact hk
  have lh : l.val ≤ h.val := by
    have bounds := support_bounds hl
    rw [range] at bounds
    exact Nat.le_trans bounds.1 bounds.2
  let W := { fs // Compatible rs fs }
  let P := fun (fs : W) => passes p q k.val (counts fs.val t) = true
  have feas (fs : W) : feasible (choices rs t) (fs.val.map (contribute t)) :=
    (feasible_iff he t _).mpr ⟨_,fs.property,rfl⟩
  have pass (fs : W) : P fs ↔ 0 ≤ total p q (fs.val.map (contribute t)) := by
    unfold P
    rw [← counts_eq fs.property t]
    exact passes_margin lowerBound (feas fs)
  step with decision_refines as ⟨r,hr⟩
  rw [hr]
  refine classify_iff_warrants P ⟨u,hu⟩ ⟨v,hv⟩ _ _ _ _ _ hk lh ?_ ?_ ?_ ?_
  · rw [pass]
    simp only [eu]
    exact passes_margin lowerBound hl
  · rw [pass]
    simp only [ev]
    exact passes_margin lowerBound hh
  · intro fs hP
    have left := (pass ⟨u,hu⟩).mp hP
    simp only [eu] at left
    exact (pass fs).mpr (Int.le_trans left (sharp hp (feas fs)).1)
  · intro fs hP
    rw [pass]
    simp only [ev]
    exact Int.le_trans ((pass fs).mp hP) (sharp hp (feas fs)).2

/-- The two support diagnostics are separate information statements. -/
theorem diagnose_support {rs : List Row} (he : ∀ r ∈ rs, eligible r = true)
    (t : Rule) (l h k : U64) (range : supportRange (choices rs t) = (l.val,h.val))
    (a b : Bool) :
    TycaRust.decision_code true l h k a b ⦃ r =>
      (r.val = 1 ↔ ∀ fs, Compatible rs fs → (counts fs t).2 < k.val) ∧
      (r.val = 2 ↔ (∃ fs, Compatible rs fs ∧ (counts fs t).2 < k.val) ∧
        (∃ fs, Compatible rs fs ∧ k.val ≤ (counts fs t).2)) ⦄ := by
  have hs := support_exact he t
  rw [range] at hs
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩,bounds⟩ := hs
  step with decision_refines as ⟨r,hr⟩
  have one : r.val = 1 ↔ h.val < k.val := by
    rw [hr]; unfold classify; split_ifs <;> simp_all
  have two : r.val = 2 ↔ l.val < k.val ∧ k.val ≤ h.val := by
    rw [hr]; unfold classify; split_ifs <;> simp_all
  rw [one,two]
  constructor
  · constructor
    · exact fun hlt fs hf => Nat.lt_of_le_of_lt (bounds fs hf).2 hlt
    · intro hall
      have hvv := hall v hv
      rw [ev] at hvv
      exact hvv
  · constructor
    · rintro ⟨hl,hh⟩
      exact ⟨⟨u,hu,by rw [eu]; exact hl⟩,⟨v,hv,by rw [ev]; exact hh⟩⟩
    · rintro ⟨⟨x,hx,lx⟩,⟨y,hy,ly⟩⟩
      exact ⟨Nat.lt_of_le_of_lt (bounds x hx).1 lx,Nat.le_trans ly (bounds y hy).2⟩

#print axioms classify_datasets
#print axioms diagnose_support
end TycaProof
