import Margins

/-! Marginal wire order. Vertices increase numerically. Within a vertex
    the least significant unset bit comes first. The recursive cube indexes
    its axes starting at that least significant bit. -/
namespace Refit

def vertex : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n+1, (b,i) => 2 * vertex n i + b.toNat

theorem vertex_bound (n : Nat) (i : Cube n) : vertex n i < 2^n := by
  induction n with
  | zero => simp [vertex]
  | succ n ih =>
    obtain ⟨b,i⟩ := i
    have := ih i
    cases b <;> simp [vertex,Nat.pow_succ] <;> omega

theorem pivot_index (n : Nat) : vertex n (pivot n) = 2^n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := vertex_bound n (pivot n)
    simp [vertex,pivot,ih,Nat.pow_succ]
    omega

theorem vertex_inj (n : Nat) (i j : Cube n) :
    vertex n i = vertex n j ↔ i = j := by
  induction n with
  | zero => cases i; cases j; exact iff_of_true rfl rfl
  | succ n ih =>
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    rw [vertex,vertex]
    change _ ↔ ((a,i) : Bool × Cube n) = (b,j)
    rw [Prod.mk.injEq,← ih i j]
    cases a <;> cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,eq_self,iff_false] <;> omega

def strideRow (i step : Nat) : List Nat :=
  if step = 0 then []
  else strideRow i (step / 2) ++ if i &&& step = 0 then [i ||| step] else []
termination_by step
decreasing_by omega

def layout (size count : Nat) : List (Nat × Nat) :=
  (List.range count).flatMap fun i => (strideRow i (size / 2)).map (i,·)

theorem row_mem (n i j : Nat) : j ∈ strideRow i (2^n / 2) ↔
    ∃ b < n, i &&& (2^b) = 0 ∧ j = i ||| (2^b) := by
  induction n with
  | zero => simp [strideRow]
  | succ n ih =>
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),strideRow,
      ite_eq_right (Nat.ne_of_gt pos),List.mem_append,ih]
    by_cases h : i &&& 2^n = 0 <;> simp [h] <;> grind

theorem stride_unique (n i : Nat) : (strideRow i (2^n / 2)).Nodup := by
  induction n with
  | zero => simp [strideRow]
  | succ n ih =>
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),strideRow,
      ite_eq_right (Nat.ne_of_gt pos)]
    split
    · rename_i unset
      have off := congrArg (fun x : Nat => x.testBit n) unset
      simp [Nat.testBit_and] at off
      rw [List.nodup_append]
      refine ⟨ih,by simp,?_⟩
      intro a ha z hz eq
      obtain ⟨b,hb',_,rfl⟩ := (row_mem _ _ _).mp ha
      have test := congrArg (fun x : Nat => x.testBit n) (eq.trans (List.mem_singleton.mp hz))
      simp [Nat.testBit_or,off,Nat.ne_of_lt hb'] at test
    · simpa

/-- Together with edge_index, every cube edge has exactly one position
    in the release, even when many edge totals have the same value. -/
theorem layout_unique (n count : Nat) : (layout (2^n) count).Nodup := by
  induction count with
  | zero => simp [layout]
  | succ count ih =>
    unfold layout at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.nodup_append]
    refine ⟨ih,(stride_unique n count).map (fun x => (count,x))
      (fun _ _ ne eq => ne (Prod.mk.inj eq).2),?_⟩
    rintro ⟨a,b⟩ ha _ hb rfl
    simp at ha hb
    omega

private theorem next_axis (a b : Bool) (x y z : Nat) :
    ((2*x+a.toNat) &&& (2*z) = 0 ∧ 2*y+b.toNat = (2*x+a.toNat) ||| (2*z)) ↔
      a = b ∧ (x &&& z = 0 ∧ y = x ||| z) := by
  have divA := Nat.and_div_two (a := 2*x+a.toNat) (b := 2*z)
  have divB := Nat.or_div_two (a := 2*x+a.toNat) (b := 2*z)
  have bitA := Nat.and_mod_two_eq_one (a := 2*x+a.toNat) (b := 2*z)
  have bitB := Nat.or_mod_two_eq_one (a := 2*x+a.toNat) (b := 2*z)
  have half : (2*x + a.toNat) / 2 = x := by cases a <;> simp <;> omega
  rw [half,Nat.mul_div_cancel_left _ (by decide)] at divA divB
  cases a <;> cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,eq_self,iff_false] at * <;>
    omega

theorem upper_row (n : Nat) (i j : Cube n) :
    vertex n j ∈ strideRow (vertex n i) (2^n / 2) ↔ Upper n i j := by
  rw [row_mem]
  induction n with
  | zero => simp [Upper]
  | succ n ih =>
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    rw [Upper,vertex,vertex]
    have first :
        ((2 * vertex n i + a.toNat) &&& 2^0 = 0 ∧
          2 * vertex n j + b.toNat = (2 * vertex n i + a.toNat) ||| 2^0) ↔
          a = false ∧ b = true ∧ i = j := by
      have divB := Nat.or_div_two (a := 2 * vertex n i + a.toNat) (b := 1)
      have bitB := Nat.or_mod_two_eq_one (a := 2 * vertex n i + a.toNat) (b := 1)
      rw [show 1/2 = (0 : Nat) by decide,Nat.or_zero] at divB
      rw [← vertex_inj n i j,Nat.pow_zero,Nat.and_one_is_mod]
      have one := bitB.mpr (Or.inr (by decide))
      clear bitB
      cases a <;> cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,eq_self,iff_false] at * <;>
        omega
    constructor
    · rintro ⟨_|z,h,hz⟩
      · exact Or.inl (first.mp hz)
      · rw [Nat.pow_succ,Nat.mul_comm (2^z)] at hz
        obtain ⟨eq,a,b⟩ := (next_axis _ _ _ _ _).mp hz
        exact Or.inr ⟨eq,(ih i j).mp ⟨z,by omega,a,b⟩⟩
    · rintro (top | ⟨eq,down⟩)
      · exact ⟨0,by omega,first.mpr top⟩
      · obtain ⟨z,h,hz⟩ := (ih i j).mpr down
        refine ⟨z+1,by omega,?_⟩
        rw [Nat.pow_succ,Nat.mul_comm (2^z)]
        exact (next_axis _ _ _ _ _).mpr ⟨eq,hz⟩

theorem edge_index (n : Nat) (i j : Cube n) :
    (vertex n i,vertex n j) ∈ layout (2^n) (2^n) ↔ Upper n i j := by
  simp [layout,List.mem_flatMap,vertex_bound,upper_row]

def totals (n : Nat) (x : Nat → Int) :=
  (layout (2^n) (2^n)).map fun e => x e.1 + x e.2

theorem equal_margins {n : Nat} {x y : Nat → Int} (h : totals n x = totals n y) :
    Same n (x ∘ vertex n) (y ∘ vertex n) := by
  rw [same_edges]
  intro i j ij
  exact List.map_inj_left.mp h _ ((edge_index _ i j).mpr ij)

theorem vertex_surj (n m : Nat) (bound : m < 2 ^ n) : ∃ i, vertex n i = m := by
  induction n generalizing m with
  | zero => exact ⟨(),by change 0 = m; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at bound
    obtain ⟨i,hi⟩ := ih (m/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one m with e|e
    · exact ⟨(false,i),by simp [vertex,hi]; omega⟩
    · exact ⟨(true,i),by simp [vertex,hi]; omega⟩

theorem layout_bounds {n i j : Nat} (h : (i,j) ∈ layout (2^n) (2^n)) :
    i < 2^n ∧ j < 2^n := by
  simp [layout,row_mem] at h
  obtain ⟨hi,b,hb,_,rfl⟩ := h
  exact ⟨hi,Nat.or_lt_two_pow hi (Nat.pow_lt_pow_right (by decide) hb)⟩

theorem wire_iff (n : Nat) (base other : Nat → Int) (zero : base (2^n - 1) = 0) :
    totals n base = totals n other ↔
      ∃ z, ∀ i, other (vertex n i) = atCount (base (vertex n i)) (up n i) z := by
  have pivotZero : (base ∘ vertex n) (pivot n) = 0 := by simp [pivot_index,zero]
  refine Iff.trans ?_ (parameterisation n (base ∘ vertex n) (other ∘ vertex n) pivotZero)
  refine ⟨equal_margins,fun same => ?_⟩
  apply List.map_inj_left.mpr
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := layout_bounds h
  obtain ⟨i,rfl⟩ := vertex_surj n a ha
  obtain ⟨j,rfl⟩ := vertex_surj n b hb
  exact (same_edges n _ _).mp same _ _ ((edge_index n i j).mp h)

def readCounts (xs : List Int) (i : Nat) := xs[i]?.getD 0

#print axioms edge_index
#print axioms layout_unique
#print axioms wire_iff
end Refit
