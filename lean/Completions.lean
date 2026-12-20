import Analysis

/-! Connect the finite extremum calculation to actual datasets.
    Rows are already projected onto the eligible field. Each unknown cell can
    be measured independently. IDs, order and all observed bits are fixed. -/
namespace Analysis
open Contribution

def Fills (v b : Nat) : Prop := b < 2 ∧ (v = 2 ∨ v = b)

def FillsBits : List Nat → List Nat → Prop
  | [], [] => True
  | v::vs, b::bs => Fills v b ∧ FillsBits vs bs
  | _, _ => False

def Completes (r f : Row) : Prop :=
  f.id = r.id ∧ FillsBits r.x f.x ∧ Fills r.y f.y

inductive Compatible : List Row → List Row → Prop where
  | nil : Compatible [] []
  | cons {r f : Row} {rs fs : List Row} :
      Completes r f → Compatible rs fs → Compatible (r :: rs) (f :: fs)

def contribute (t : Rule) (r : Row) : Contribution :=
  if matchesRule t r then if r.y == 1 then yes else no else skip

def choices (rs : List Row) (t : Rule) : Choices := rs.map (alternatives · t)

theorem fillBits_iff {xs bs : List Nat} (h : ∀ x ∈ xs, x < 3) :
    bs ∈ fillBits xs ↔ FillsBits xs bs := by
  induction xs generalizing bs with
  | nil => cases bs <;> simp [fillBits, FillsBits]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, y < 3 := fun y hy => h y (by simp [hy])
    cases bs with
    | nil => simp [fillBits, FillsBits]
    | cons b bs =>
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        simp [fillBits, FillsBits, ih hs, Fills] <;> grind

theorem completes_observed {r f : Row} (h : Completes r f) : observed f = true := by
  have aux {xs bs} (hf : FillsBits xs bs) : ∀ b ∈ bs, b < 2 := by
    induction xs generalizing bs with
    | nil => cases bs <;> simp_all [FillsBits]
    | cons x xs ih =>
      cases bs with
      | nil => simp
      | cons b bs => exact List.forall_mem_cons.mpr ⟨hf.1.1, ih hf.2⟩
  simp [observed, h.2.2.1]
  exact aux h.2.1

def contributionAt (hit : Bool) (b : Nat) : Contribution :=
  if hit then if b == 1 then yes else no else skip

theorem outcome_iff {y : Nat} (hy : y < 3) (hit : Bool) (c : Contribution) :
    c ∈ (if hit then if y == 2 then [no,yes] else if y == 1 then [yes] else [no]
           else [skip]) ↔ ∃ b, Fills y b ∧ contributionAt hit b = c := by
  have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  have bit (P : Nat → Prop) : (∃ b, b < 2 ∧ P b) ↔ P 0 ∨ P 1 := by
    constructor
    · rintro ⟨b,hb,hp⟩
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> simp [hp]
    · rintro (h|h)
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
  simp only [Fills,and_assoc,bit]
  rcases this with rfl | rfl | rfl <;> cases hit <;> cases c <;> decide

theorem alternatives_iff {r : Row} (h : eligible r = true) (t : Rule) (c : Contribution) :
    c ∈ alternatives r t ↔ ∃ f, Completes r f ∧ contribute t f = c := by
  simp [eligible] at h
  simp only [alternatives,List.mem_flatMap,fillBits_iff h.2,outcome_iff h.1]
  constructor
  · rintro ⟨xs,hx,y,hy,hc⟩
    exact ⟨⟨r.id,xs,y⟩, ⟨rfl,hx,hy⟩, hc⟩
  · rintro ⟨f,⟨_,hx,hy⟩,hc⟩
    exact ⟨f.x,hx,f.y,hy,hc⟩

theorem feasible_iff {rs : List Row} (he : ∀ r ∈ rs, eligible r = true) (t : Rule)
    (w : List Contribution) :
    feasible (choices rs t) w ↔ ∃ fs, Compatible rs fs ∧ fs.map (contribute t) = w := by
  induction rs generalizing w with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[], .nil, rfl⟩
    · rintro ⟨fs,h,rfl⟩; cases h; exact .nil
  | cons r rs ih =>
    have hr := he r (by simp)
    have hs : ∀ x ∈ rs, eligible x = true := fun x hx => he x (by simp [hx])
    constructor
    · intro h
      cases h with
      | cons hc hw =>
        obtain ⟨f,hf,rfl⟩ := (alternatives_iff hr t _).mp hc
        obtain ⟨fs,hfs,rfl⟩ := (ih hs _).mp hw
        exact ⟨f::fs,.cons hf hfs,rfl⟩
    · rintro ⟨fs,h,rfl⟩
      cases h with
      | cons hf hfs =>
        exact .cons ((alternatives_iff hr t _).mpr ⟨_,hf,rfl⟩) ((ih hs _).mpr ⟨_,hfs,rfl⟩)

theorem counts_eq {rs fs : List Row} (h : Compatible rs fs) (t : Rule) :
    consistencyCounts (fs.map (contribute t)) = counts fs t := by
  induction h with
  | nil => rfl
  | @cons r f rs fs hf _ ih =>
    have hf' := completes_observed hf
    cases hm : matchesRule t f <;> cases hy : f.y == 1 <;>
      simp [consistencyCounts, counts, positive, matched, scored, contribute, hf', hm, hy] at * <;>
      omega


theorem choices_nonempty {rs : List Row} (he : ∀ r ∈ rs, eligible r = true) (t : Rule) :
    ∀ d ∈ choices rs t, d ≠ [] := by
  have aux (xs : List Nat) (hx : ∀ b ∈ xs, b < 3) : ∃ bs, FillsBits xs bs := by
    induction xs with
    | nil => exact ⟨[], trivial⟩
    | cons x xs ih =>
      have h := hx x (by simp)
      obtain ⟨bs,hb⟩ := ih (fun b bh => hx b (by simp [bh]))
      exact ⟨(x % 2)::bs, ⟨by unfold Fills; omega, hb⟩⟩
  intro d hd
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
  have hel := he r hr
  have hh := hel
  simp [eligible] at hh
  obtain ⟨bs,hb⟩ := aux r.x hh.2
  let f : Row := ⟨r.id, bs, r.y % 2⟩
  have h : Completes r f := ⟨rfl,hb,by dsimp [Fills,f]; omega⟩
  exact List.ne_nil_of_mem ((alternatives_iff hel t _).mpr ⟨f,h,rfl⟩)

/-- Both support diagnostics have witnesses even when ratios are undefined. -/
theorem support_attained (xs : Choices) (hne : ∀ d ∈ xs, d ≠ []) :
    (∃ w, feasible xs w ∧ (consistencyCounts w).2 = (supportRange xs).1) ∧
    (∃ w, feasible xs w ∧ (consistencyCounts w).2 = (supportRange xs).2) := by
  induction xs with
  | nil => exact ⟨⟨[],.nil,rfl⟩,⟨[],.nil,rfl⟩⟩
  | cons d ds ih =>
    obtain ⟨⟨u,hu,lu⟩,⟨v,hv,lv⟩⟩ := ih (fun x hx => hne x (by simp [hx]))
    have ex : ∃ a, a ∈ d := by
      have := hne d (by simp)
      cases d <;> simp_all
    obtain ⟨a,ha⟩ := ex
    simp only [consistencyCounts,supportRange] at lu lv
    constructor
    · by_cases s : skip ∈ d
      · exact ⟨skip::u, .cons s hu, by simp [supportRange,consistencyCounts,s,lu]⟩
      · have na : a ≠ skip := by grind
        exact ⟨a::u,.cons ha hu,by simp [supportRange,consistencyCounts,s,na,lu]⟩
    · by_cases s : d.any (· != skip) = true
      · obtain ⟨b,hb,nb⟩ := List.any_eq_true.mp s
        exact ⟨b::v,.cons hb hv, by simp [supportRange,consistencyCounts,s,nb,lv]⟩
      · have na : a = skip := by
          apply Classical.byContradiction
          intro h
          exact s (List.any_eq_true.mpr ⟨a,ha,by simpa using h⟩)
        exact ⟨a::v,.cons ha hv, by simp [supportRange,consistencyCounts,s,na,lv]⟩

theorem realised_counts {rs : List Row} (he : ∀ r ∈ rs, eligible r = true) {t : Rule}
    {w : List Contribution} (hw : feasible (choices rs t) w) :
    ∃ fs, Compatible rs fs ∧ counts fs t = consistencyCounts w := by
  obtain ⟨fs,h,rfl⟩ := (feasible_iff he t _).mp hw
  exact ⟨fs,h,(counts_eq h t).symm⟩

/-- Exact support of the least and most supported compatible datasets. -/
theorem support_exact {rs : List Row} (he : ∀ r ∈ rs, eligible r = true) (t : Rule) :
    let range := supportRange (choices rs t)
    (∃ fs, Compatible rs fs ∧ (counts fs t).2 = range.1) ∧
    (∃ fs, Compatible rs fs ∧ (counts fs t).2 = range.2) ∧
    ∀ fs, Compatible rs fs → range.1 ≤ (counts fs t).2 ∧ (counts fs t).2 ≤ range.2 := by
  obtain ⟨⟨u,hu,lu⟩,⟨v,hv,lv⟩⟩ := support_attained _ (choices_nonempty he t)
  obtain ⟨a,ha,ea⟩ := realised_counts he hu
  obtain ⟨b,hb,eb⟩ := realised_counts he hv
  refine ⟨⟨a,ha,by rw [ea,lu]⟩,⟨b,hb,by rw [eb,lv]⟩,?_⟩
  intro fs hf
  rw [← counts_eq hf t]
  exact support_bounds ((feasible_iff he t _).mpr ⟨fs,hf,rfl⟩)

theorem passes_margin {xs : Choices} {w : List Contribution} {p q k : Nat}
    (hk : k ≤ (supportRange xs).1) (hw : feasible xs w) :
    passes p q k (consistencyCounts w) = true ↔ 0 ≤ total p q w := by
  simp [passes,margin_iff,Nat.le_trans hk (support_bounds hw).1]

#print axioms feasible_iff
#print axioms counts_eq
#print axioms support_exact
end Analysis
