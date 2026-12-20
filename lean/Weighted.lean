import Analysis

/-! Reductions for the fixed, per-case weight policy. These statements refer
    to the same totals used by the report checker. The crisp reduction starts
    at binary rule memberships, before calculating the three weighted sums. -/
namespace Analysis.Weighted

abbrev Observation := List Nat × Nat × Nat
abbrev Mass := Nat × Nat × Nat × Nat
abbrev S := 1000000

def degree (t : Rule) (xs : List Nat) :=
  (t.map (fuzzyTerm S · xs)).foldl max 0

def step (t : Rule) (weighted : Bool) (a : Mass) (r : Observation) : Mass :=
  let (n,d,v,s) := a
  let (xs,y,w) := r
  let w := if weighted then w else S
  let x := degree t xs
  (n+w*min x y, d+w*x, v+w*y, s + if w*x > 0 then 1 else 0)

theorem totals (rs : List Observation) (t : Rule) (weighted : Bool) :
    fuzzyTotals rs t weighted = rs.foldl (step t weighted) (0,0,0,0) := rfl

theorem zero_weight (before after : List Observation) (t : Rule) (xs : List Nat) (y : Nat) :
    fuzzyTotals (before ++ (xs,y,0) :: after) t true = fuzzyTotals (before ++ after) t true := by
  have zero (a : Mass) : step t true a (xs,y,0) = a := by simp [step]
  simp [totals,List.foldl_append,zero]

theorem unit_weights (rs : List Observation) (t : Rule) (h : ∀ r ∈ rs, r.2.2 = S) :
    fuzzyTotals rs t true = fuzzyTotals rs t false := by
  rw [totals,totals]
  suffices ∀ a, rs.foldl (step t true) a = rs.foldl (step t false) a from this _
  induction rs with
  | nil => intro a; rfl
  | cons r rs ih =>
    intro a
    have eq : step t true a r = step t false a r := by simp [step, h r (by simp)]
    simp only [List.foldl_cons,eq]
    exact ih (fun x hx => h x (by simp [hx])) _

def invariant (a : Mass) : Prop :=
  a.1 ≤ a.2.1 ∧ a.1 ≤ a.2.2.1 ∧ (a.2.1 = 0 ↔ a.2.2.2 = 0)

/-- Both ratios are bounded by one when defined. The consistency denominator
    is positive exactly when at least one case has positive match mass. -/
theorem mass_bounds (rs : List Observation) (t : Rule) (weighted : Bool) :
    invariant (fuzzyTotals rs t weighted) := by
  rw [totals]
  suffices ∀ a, invariant a → invariant (rs.foldl (step t weighted) a) from this _ (by simp [invariant])
  induction rs with
  | nil => exact fun _ ha => ha
  | cons r rs ih =>
    intro a ha
    apply ih
    let x := degree t r.1
    let w := if weighted then r.2.2 else S
    have hd := Nat.mul_le_mul_left w (Nat.min_le_left x r.2.1)
    have hv := Nat.mul_le_mul_left w (Nat.min_le_right x r.2.1)
    refine ⟨Nat.add_le_add ha.1 hd, Nat.add_le_add ha.2.1 hv, ?_⟩
    change a.2.1 + w*x = 0 ↔ a.2.2.2 + (if w*x > 0 then 1 else 0) = 0
    have hs := ha.2.2
    split <;> omega

/-- Count binary matches, successes, and positive outcomes in the retained
    cases. This uses no fuzzy products or division. -/
def crisp (t : Rule) (a : Mass) (r : Observation) : Mass :=
  let (n,d,v,s) := a
  let (xs,y,w) := r
  if w = 0 then a else
    let x := degree t xs
    (n + if x = S ∧ y = S then 1 else 0, d + if x = S then 1 else 0,
     v + if y = S then 1 else 0, s + if x = S then 1 else 0)

def scale (a : Mass) : Mass :=
  (a.1*(S*S),a.2.1*(S*S),a.2.2.1*(S*S),a.2.2.2)

def binary (x : Nat) := x = 0 ∨ x = S

theorem crisp_reduction (rs : List Observation) (t : Rule)
    (h : ∀ r ∈ rs, binary (degree t r.1) ∧ binary r.2.1 ∧ binary r.2.2) :
    fuzzyTotals rs t true = scale (rs.foldl (crisp t) (0,0,0,0)) := by
  rw [totals]
  suffices ∀ a, rs.foldl (step t true) (scale a) = scale (rs.foldl (crisp t) a) from this (0,0,0,0)
  induction rs with
  | nil => intro a; rfl
  | cons r rs ih =>
    intro a
    have eq : step t true (scale a) r = scale (crisp t a r) := by
      obtain ⟨hx,hy,hw⟩ := h r (by simp)
      rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hw with hw|hw <;>
        simp [step,scale,crisp,hx,hy,hw,Nat.add_mul,S]
    simp only [List.foldl_cons,eq]
    exact ih (fun x hx => h x (by simp [hx])) _

#print axioms zero_weight
#print axioms unit_weights
#print axioms mass_bounds
#print axioms crisp_reduction
end Analysis.Weighted
