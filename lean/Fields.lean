import Analysis

/-! Ordered projections. All masks use the first selected condition as the
    most significant bit. The outcome occupies the low bit until scoring. -/
namespace Fields
open Analysis

def pack (p : Nat → Bool) (xs : List Nat) :=
  xs.foldl (fun w v => 2*w + (p v).toNat) 0

def mask (xs : List Nat) (v : Nat) := pack (· == v) xs

@[simp] theorem pack_last (p : Nat → Bool) (xs : List Nat) (x : Nat) :
    pack p (xs ++ [x]) = 2 * pack p xs + (p x).toNat := by
  simp [pack,List.foldl_append]

theorem pack_bound (p : Nat → Bool) (xs : List Nat) :
    pack p xs < 2 ^ xs.length := by
  suffices ∀ ys : List Nat, pack p ys.reverse < 2 ^ ys.reverse.length from
    by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => simp [pack]
  | cons y ys ih =>
    rw [List.reverse_cons,pack_last,List.length_append,List.length_singleton,Nat.pow_succ]
    have h : (p y).toNat ≤ 1 := by cases p y <;> decide
    omega

theorem mask_zero (xs : List Nat) (v : Nat) : mask xs v = 0 ↔ v ∉ xs := by
  suffices ∀ ys : List Nat, mask ys.reverse v = 0 ↔ v ∉ ys.reverse from
    by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => simp [mask,pack]
  | cons y ys ih =>
    unfold mask at *
    rw [List.reverse_cons,pack_last]
    by_cases h : y = v
    · simp [h]
    · have eq : (y == v) = false := by simp [h]
      simp [eq,Ne.symm h]
      rw [← List.mem_reverse,← ih]; omega

theorem mask_outcome (xs : List Nat) (y v : Nat) :
    mask (xs ++ [y]) v / 2 = mask xs v ∧
    (mask (xs ++ [y]) v % 2 = 1 ↔ y = v) := by
  unfold mask
  rw [pack_last]
  by_cases h : y = v
  · simp [h]; omega
  · have eq : (y == v) = false := by simp [h]
    simp [eq,h]

theorem status (r : Row) (valid : ∀ v ∈ r.y :: r.x, v ≤ 3) :
    (eligible r = true ↔ mask (r.x ++ [r.y]) 3 = 0) ∧
    (observed r = true ↔ mask (r.x ++ [r.y]) 3 = 0 ∧ mask (r.x ++ [r.y]) 2 = 0) := by
  simp only [eligible,observed,List.all_eq_true,decide_eq_true_eq,mask_zero]
  have rev (n : Nat) : n ∈ r.x ++ [r.y] ↔ n ∈ r.y :: r.x := by simp [or_comm]
  rw [rev,rev]
  constructor
  · exact ⟨fun h a => Nat.lt_irrefl _ (h _ a),fun h v hv => by
      have := valid v hv
      have : v ≠ 3 := fun e => h (e ▸ hv)
      omega⟩
  · refine ⟨fun h => ⟨fun a => by have := h 3 a; omega,
      fun a => Nat.lt_irrefl _ (h _ a)⟩,?_⟩
    rintro ⟨a,b⟩ v hv
    have := valid v hv
    have : v ≠ 3 := fun e => a (e ▸ hv)
    have : v ≠ 2 := fun e => b (e ▸ hv)
    omega

private theorem next (a b c : Nat) (x v : Nat) (hx : x < 2) (hv : v ≤ 2) :
    ((2*a + (x == 1).toNat) &&& (2*b + (v != 0).toNat)) = 2*c + (v == 2).toNat ↔
      a &&& b = c ∧ (v = 0 ∨ v = x + 1) := by
  generalize ha : 2*a + (x == 1).toNat = l
  generalize hb : 2*b + (v != 0).toNat = r
  have div := Nat.and_div_two (a := l) (b := r)
  have rem := Nat.and_mod_two_eq_one (a := l) (b := r)
  have cx : x = 0 ∨ x = 1 := by omega
  have cv : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases cx with rfl|rfl <;> rcases cv with rfl|rfl|rfl <;>
    simp at ha hb ⊢ <;>
    rw [show l / 2 = a by omega,show r / 2 = b by omega] at div <;> omega

theorem accepts_mask (t xs : List Nat) (w : t.length = xs.length)
    (tv : ∀ v ∈ t, v ≤ 2) (xv : ∀ x ∈ xs, x < 2) :
    accepts t xs = true ↔ (mask xs 1 &&& pack (· != 0) t) = mask t 2 := by
  suffices ∀ a b : List Nat, a.length = b.length →
      (∀ v ∈ a, v ≤ 2) → (∀ x ∈ b, x < 2) →
      (accepts a.reverse b.reverse = true ↔
        (mask b.reverse 1 &&& pack (· != 0) a.reverse) = mask a.reverse 2) from
    by simpa using this t.reverse xs.reverse (by simpa) (by simpa) (by simpa)
  intro a
  induction a with
  | nil => intro b l _ _; cases b <;> simp_all [accepts,mask,pack]
  | cons v a ih =>
    intro b l tv xv
    cases b with
    | nil => simp at l
    | cons x b =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      have ar : a.reverse.length = b.reverse.length := by simpa
      obtain ⟨hv,ta⟩ := List.forall_mem_cons.mp tv
      obtain ⟨hx,xb⟩ := List.forall_mem_cons.mp xv
      have tail := ih b l ta xb
      simp only [List.reverse_cons,mask,pack_last,next _ _ _ _ _ hx hv]
      simp [accepts,mask,ar,List.zip_append ar] at tail ⊢
      grind

#print axioms status
#print axioms accepts_mask
end Fields
