import Analysis

/-! A projection preserves the possible contributions of each case, including
    optional matches. Multiplicity within a case does not change attainability.
    Multiplicity across cases is retained by the list. -/
namespace Wire
open Analysis Contribution
def rule : Rule := [[2]]

def row (i byte : Nat) : Row := ⟨i,[byte / 3],byte % 3⟩

def rows : List Nat → Nat → List Row
  | [], _ => []
  | b::bs, i => row i b :: rows bs (i+1)


def profile (d : List Contribution) :=
  (d.contains no, d.contains skip, d.contains yes)

def projects (rs : List Row) (t : Rule) (bs : List Nat) : Bool :=
  bs.all (· < 9) &&
  bs.map (· % 3) == rs.map Row.y &&
  (choicesFor rs t).map profile == (choicesFor (rows bs 0) rule).map profile
where
  choicesFor (data : List Row) (terms : Rule) := data.map (alternatives · terms)

theorem feasible_profiles {ds es : Choices} (eq : ds.map profile = es.map profile)
    {w : List Contribution} (hw : feasible ds w) : feasible es w := by
  induction hw generalizing es with
  | nil => cases es <;> simp_all; exact .nil
  | @cons d c ds cs h _ ih =>
    cases es with
    | nil => simp at eq
    | cons e es =>
      simp only [List.map_cons,List.cons.injEq] at eq
      refine .cons ?_ (ih eq.2)
      have hd := eq.1
      simp [profile] at hd
      cases c <;> simp_all

end Wire
