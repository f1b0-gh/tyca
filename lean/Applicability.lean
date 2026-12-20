import Std

/-!

Can the Boolean function determine the field of the source expression?
Restrict the universe to the target where the outcome applies. Each atom
has a fixed applicability predicate on this universe. There are no constants
or external filters in this language. Observation masks are separate.
-/
namespace TycaScope

inductive Expr (V : Type) where
  | atom (v : V)
  | neg (e : Expr V)
  | con (p q : Expr V)
  | dis (p q : Expr V)

variable {V I : Type}

def value : Expr V → (V → Bool) → Bool
  | .atom v, ρ => ρ v
  | .neg e, ρ => !(value e ρ)
  | .con p q, ρ => value p ρ && value q ρ
  | .dis p q, ρ => value p ρ || value q ρ

/-- Strict applicability requires every mentioned atom, even in a disjunction. -/
def field (D : V → I → Prop) : Expr V → I → Prop
  | .atom v, i => D v i
  | .neg e, i => field D e i
  | .con p q, i => field D p i ∧ field D q i
  | .dis p q, i => field D p i ∧ field D q i

def splitOn (a b : V) : Expr V :=
  .dis (.con (.atom a) (.atom b)) (.con (.neg (.atom a)) (.atom b))

theorem collapse (a b : V) : value (splitOn a b) = value (.atom b) := by
  funext ρ
  simp only [splitOn, value]
  cases ρ a <;> simp

/-- Exact test for reusing a bare B in this one rewrite. -/
theorem reuse_iff (D : V → I → Prop) (a b : V) :
    (∀ i, field D (splitOn a b) i ↔ field D (.atom b) i) ↔
    (∀ i, D b i → D a i) := by
  simp only [splitOn, field]
  constructor
  · intro eq i hb
    exact ((eq i).mpr hb).1.1
  · intro sub i
    exact ⟨fun h => h.1.2, fun hb => ⟨⟨sub i hb, hb⟩, ⟨sub i hb, hb⟩⟩⟩

/-- A decoder may know D but gets only the classical function of the input. -/
def Recoverable (D : V → I → Prop) : Prop :=
  ∃ readField : ((V → Bool) → Bool) → I → Prop,
    ∀ e i, readField (value e) i ↔ field D e i

theorem recoverable_iff (D : V → I → Prop) :
    Recoverable D ↔ (∀ a b i, D a i ↔ D b i) := by
  constructor
  · rintro ⟨readField, ok⟩
    have sub (a b : V) : ∀ i, D b i → D a i := by
      apply (reuse_iff D a b).mp
      intro i
      rw [← ok, ← ok, collapse]
    exact fun a b i => ⟨sub b a i, sub a b i⟩
  · intro same
    refine ⟨fun _ i => ∀ a, D a i, ?_⟩
    intro e i
    change (∀ a, D a i) ↔ field D e i
    induction e with
    | atom a => exact ⟨fun h => h a, fun h b => (same a b i).mp h⟩
    | neg _ ih => exact ih
    | con _ _ hp hq | dis _ _ hp hq => simp only [field, ← hp, ← hq, and_self]

/- One always eligible case (none) plus a different case (some j)
   excluded by each potential extra condition j. B applies everywhere.
   A source splits B on exactly the conditions selected by s. -/
def jointField (s : V → Bool) (x : Option V) : Prop :=
  ∀ j, s j = true → x ≠ some j

theorem distinct_labels {Label : Type} (encode : (V → Bool) → Label)
    (decode : Label → Option V → Prop)
    (ok : ∀ s x, decode (encode s) x ↔ jointField s x)
    (s t : V → Bool) (same : encode s = encode t) : s = t := by
  have excluded (u : V → Bool) (j : V) :
      decode (encode u) (some j) ↔ u j = false := by
    rw [ok]
    constructor
    · intro h
      cases hj : u j with
      | false => rfl
      | true => exact False.elim (h j hj rfl)
    · intro hj k hk e
      have eq : j = k := Option.some.inj e
      rw [← eq, hj] at hk
      contradiction
  funext j
  have h := (excluded s j).symm.trans (by rw [same, excluded])
  cases hs : s j <;> cases ht : t j <;> simp_all

#print axioms collapse
#print axioms reuse_iff
#print axioms recoverable_iff
#print axioms distinct_labels

/-- In the two match sets there are c shared, d left-only and k right-only
observations. Each triple of success counts is allowed. The decision uses
the number of successes followed by the number of matches. -/
def Agree (P : Nat → Nat → Prop) (c d k : Nat) : Prop :=
  ∀ s ≤ c, ∀ x ≤ d, ∀ y ≤ k, P (s + x) (c + d) ↔ P (s + y) (c + k)

private theorem noExclusiveMatches {P : Nat → Nat → Prop} {c d k : Nat}
    (zero : ¬ P 0 (c + d)) (full : P (c + d) (c + d))
    (h : Agree P c d k) : d = 0 := by
  apply Classical.byContradiction
  intro hd
  have fails : ∀ i ≤ c, ¬ P i (c + d) := by
    intro i
    induction i with
    | zero => intro _; exact zero
    | succ i ih =>
      intro hi hp
      have h₁ := (h i (by omega) 1 (by omega) 0 (by omega)).mp hp
      exact ih (by omega) ((h i (by omega) 0 (by omega) 0 (by omega)).mpr h₁)
  have h₂ := (h c (by omega) d (by omega) 0 (by omega)).mp full
  exact fails c (by omega) ((h c (by omega) 0 (by omega) 0 (by omega)).mpr h₂)

/-- Any count rule distinguishing zero from perfect consistency on
both nonempty sets agrees for all assignments exactly on equal supports. -/
theorem agree_iff {P : Nat → Nat → Prop} {c d k : Nat}
    (zero : ∀ m, 0 < m → ¬ P 0 m) (full : ∀ m, 0 < m → P m m)
    (left : 0 < c + d) (right : 0 < c + k) :
    Agree P c d k ↔ d = 0 ∧ k = 0 := by
  constructor
  · intro h
    have rev : Agree P c k d := fun s hs y hy x hx => (h s hs x hx y hy).symm
    exact ⟨noExclusiveMatches (zero _ left) (full _ left) h,
      noExclusiveMatches (zero _ right) (full _ right) rev⟩
  · rintro ⟨rfl, rfl⟩ s _ x hx y hy
    have : x = y := by omega
    rw [this]

/-- An inclusive rational consistency cutoff a/b, with 0 < a ≤ b. -/
def Pass (a b p m : Nat) : Prop := a * m ≤ b * p

theorem cutoff_agree_iff {a b c d k : Nat} (ha : 0 < a) (hab : a ≤ b)
    (left : 0 < c + d) (right : 0 < c + k) :
    Agree (Pass a b) c d k ↔ d = 0 ∧ k = 0 := by
  apply agree_iff _ _ left right
  · intro m hm
    unfold Pass
    rw [Nat.mul_zero]
    exact Nat.not_le.mpr (Nat.mul_pos ha hm)
  · intro m _
    exact Nat.mul_le_mul_right m hab

#print axioms agree_iff
#print axioms cutoff_agree_iff
end TycaScope
