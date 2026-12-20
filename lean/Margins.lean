import Refit

/-! Interpretation of the equations checked at each vertex. The zero pivot
    is a choice of origin and need not be a feasible success table. -/
namespace Refit

/-- Move from 0 to 1 in exactly one coordinate. -/
def Upper : (n : Nat) → Cube n → Cube n → Prop
  | 0, _, _ => False
  | n+1, (a,i), (b,j) =>
    (a = false ∧ b = true ∧ i = j) ∨ (a = b ∧ Upper n i j)

theorem no_above (n : Nat) (i : Cube n) : ¬ Upper n (pivot n) i := by
  induction n with
  | zero => simp [Upper]
  | succ n ih =>
    obtain ⟨b,i⟩ := i
    simp [Upper,pivot,ih]

theorem same_edges (n : Nat) (f g : Cube n → Int) :
    Same n f g ↔ ∀ i j, Upper n i j → f i + f j = g i + g j := by
  induction n with
  | zero => simp [Upper,Same]
  | succ n ih =>
    rw [Same]
    constructor
    · rintro ⟨axis,slices⟩ ⟨a,i⟩ ⟨b,j⟩ step
      simp only [Upper] at step
      rcases step with ⟨rfl,rfl,rfl⟩ | ⟨rfl,h⟩
      · exact axis _
      · exact (ih _ _).mp (slices _) _ _ h
    · intro h
      refine ⟨fun i => h (false,i) (true,i) (by simp [Upper]),fun b => ?_⟩
      exact (ih _ _).mpr fun i j edge => h (b,i) (b,j) (by simp [Upper,edge])

def Satisfies {n : Nat} (totals : Cube n → Cube n → Nat) (g : Cube n → Int) :=
  ∀ i j, Upper n i j → g i + g j = (totals i j : Int)

/-- For a signed base with zero pivot, each edge on a path to the pivot
    adds at most one unsigned 64-bit total to the absolute bound. -/
theorem offset_bound (n : Nat) (base : Cube n → Int) (zero : base (pivot n) = 0)
    (edges : ∀ i j, Upper n i j → 0 ≤ base i + base j ∧ base i + base j < 2^64) :
    ∀ i, -(n : Int) * 2^64 ≤ base i ∧ base i ≤ (n : Int) * 2^64 := by
  induction n with
  | zero =>
    intro i
    cases i
    simp [pivot] at zero
    simp [zero]
  | succ n ih =>
    have prev := ih (fun i => base (true,i)) zero
      (fun i j e => edges _ _ (by simp [Upper,e]))
    rintro ⟨b,i⟩
    have right := prev i
    have pair := edges (false,i) (true,i) (by simp [Upper])
    cases b <;> simp only [Int.natCast_succ] <;> omega

theorem compatible_edges {n : Nat} {totals : Cube n → Cube n → Nat}
    {base : Cube n → Int} (zero : base (pivot n) = 0)
    (ok : Satisfies totals base) (g : Cube n → Int) :
    Satisfies totals g ↔ ∃ z, ∀ i, g i = atCount (base i) (up n i) z := by
  rw [← parameterisation n base g zero,same_edges]
  exact ⟨fun h i j e => (ok i j e).trans (h i j e).symm,
    fun h i j e => (h i j e).symm.trans (ok i j e)⟩

#print axioms offset_bound
#print axioms compatible_edges
end Refit
