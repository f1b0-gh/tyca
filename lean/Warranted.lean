import Bindings
import Completions

/-! What an accepted independent binary inference entails. The alternatives
    quantify over complete datasets keeping case identities and observed
    cells fixed. Threshold equality counts as passing. -/
namespace Bindings
open Named Analysis Document

def Guaranteed (rs : List Row) (t : Rule) (k : Nat) :=
  ∀ fs, Compatible rs fs → k ≤ (counts fs t).2

inductive Warranted (rs : List Row) (t : Rule) (p q k : Nat) : String → Prop where
  | insufficient (below : ∀ fs, Compatible rs fs → (counts fs t).2 < k) :
      Warranted rs t p q k "insufficient_support"
  | uncertain (below : ∃ fs, Compatible rs fs ∧ (counts fs t).2 < k)
      (enough : ∃ fs, Compatible rs fs ∧ k ≤ (counts fs t).2) :
      Warranted rs t p q k "uncertain_support"
  | proved (support : Guaranteed rs t k)
      (all : ∀ fs, Compatible rs fs → passes p q k (counts fs t) = true) :
      Warranted rs t p q k "proved"
  | refuted (support : Guaranteed rs t k)
      (none : ∀ fs, Compatible rs fs → passes p q k (counts fs t) = false) :
      Warranted rs t p q k "refuted"
  | openCase (support : Guaranteed rs t k)
      (yes : ∃ fs, Compatible rs fs ∧ passes p q k (counts fs t) = true)
      (no : ∃ fs, Compatible rs fs ∧ passes p q k (counts fs t) = false) :
      Warranted rs t p q k "underdetermined"

theorem decision_sound (rs : List Row) (he : ∀ r ∈ rs, eligible r = true) (t : Rule)
    (p q k : Nat) (hp : p ≤ q) :
    ∃ name, findings[verdict (choices rs t) p q k]? = some name ∧ Warranted rs t p q k name := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩,bounds⟩ := support_exact he t
  unfold verdict
  dsimp only
  split
  · rename_i h
    exact ⟨_,rfl,.insufficient fun fs hf => Nat.lt_of_le_of_lt (bounds fs hf).2 h⟩
  rename_i hmax
  split
  · rename_i hmin
    exact ⟨_,rfl,.uncertain ⟨a,ha,by rw [ea]; exact hmin⟩
      ⟨b,hb,by rw [eb]; exact Nat.le_of_not_lt hmax⟩⟩
  rename_i hmin
  have enough := Nat.le_of_not_lt hmin
  have support : Guaranteed rs t k := fun fs hf => Nat.le_trans enough (bounds fs hf).1
  obtain ⟨lo,hi⟩ := attained _ (choices_nonempty he t)
  have feas (fs) (h : Compatible rs fs) : feasible (choices rs t) (fs.map (contribute t)) :=
    (feasible_iff he t _).mpr ⟨_,h,rfl⟩
  split
  · rename_i lower
    refine ⟨"proved",rfl,.proved support ?_⟩
    intro fs h
    rw [← counts_eq h t,passes_margin enough (feas fs h)]
    exact Int.le_trans ((passes_margin enough lo).mp lower) (sharp hp (feas fs h)).1
  rename_i lower
  split
  · rename_i upper
    obtain ⟨u,hu,eu⟩ := realised_counts he lo
    obtain ⟨v,hv,ev⟩ := realised_counts he hi
    exact ⟨"underdetermined",rfl,.openCase support ⟨v,hv,by rw [ev]; exact upper⟩
      ⟨u,hu,by rw [eu]; exact Bool.eq_false_iff.mpr lower⟩⟩
  · rename_i upper
    refine ⟨"refuted",rfl,.refuted support ?_⟩
    intro fs h
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,← counts_eq h t,passes_margin enough (feas fs h)]
    exact fun ok => upper ((passes_margin enough hi).mpr
      (Int.le_trans ok (sharp hp (feas fs h)).2))

theorem policy_valid {v : Value} {s : Study} (h : Named.project v = some s) : s.p ≤ s.q := by
  simp [Named.project,guard,Option.bind_eq_some_iff] at h
  grind

/-- All input strings are covered. The applicable case includes a witness
    for both outcomes when the conclusion is underdetermined. -/
theorem document_warrant {raw : String} {r : Record}
    (decoded : read raw = some r) (op : r.op = "infer") (checked : check r = true) :
    ∃ s t name, (r.request.get "problem" >>= Named.project) = some s ∧
      (r.request.get "rule" >>= rule) = some t ∧
      (r.result.get "decision" >>= conclusion) = some name ∧
      if s.whole && !s.rows.all eligible then name = "inapplicable"
      else Warranted (s.rows.filter eligible) t s.p s.q s.k name := by
  obtain ⟨_,s,t,hs,ht,h⟩ := inference decoded op checked
  obtain ⟨_,_,policy⟩ := Option.bind_eq_some_iff.mp hs
  unfold finding at h
  split at h
  · rename_i outside
    exact ⟨s,t,"inapplicable",hs,ht,h,by rw [ite_eq_left outside]⟩
  · rename_i applicable
    have he : ∀ x ∈ s.rows.filter eligible, eligible x = true :=
      fun _ mem => (List.mem_filter.mp mem).2
    obtain ⟨name,eq,sound⟩ := decision_sound _ he t _ _ s.k (policy_valid policy)
    exact ⟨s,t,name,hs,ht,h.trans eq,by rw [ite_eq_right applicable]; exact sound⟩

#print axioms document_warrant
end Bindings
