import Gate

/-! Prefix soundness and exact evidence dependencies for checked histories.
    The fixed request determines the population, rule and policy. Each
    hypothetical withdrawal restores unknown cells in the current frame. -/
namespace Research
open Document Analysis Named Reports Bindings

def Meaning (s : Study) (t : Rule) (rs : List Row) (name : String) : Prop :=
  if s.whole && !rs.all eligible then name = "inapplicable"
  else Warranted (rs.filter eligible) t s.p s.q s.k name

theorem result_sound (s : Study) (t : Rule) (rs : List Row) (hp : s.p ≤ s.q) :
    Meaning s t rs (result s t rs) := by
  unfold Meaning result valuation
  simp only [finding]
  split
  · rfl
  · have he : ∀ r ∈ rs.filter eligible, eligible r = true :=
      fun _ h => (List.mem_filter.mp h).2
    obtain ⟨name,eq,sound⟩ := decision_sound _ he t _ _ s.k hp
    unfold choices at eq
    rw [eq]
    exact sound

theorem unique {s : Study} {t : Rule} {rs : List Row} {a b : String}
    (ha : Meaning s t rs a) (hb : Meaning s t rs b) : a = b := by
  unfold Meaning at *
  split at ha <;> rename_i h
  · rw [ite_eq_left h] at hb
    exact ha.trans hb.symm
  rw [ite_eq_right h] at hb
  have he : ∀ r ∈ rs.filter eligible, eligible r = true :=
    fun _ m => (List.mem_filter.mp m).2
  obtain ⟨fs,hf,_⟩ := (support_exact he t).1
  cases ha <;> cases hb <;> first | rfl | (unfold Guaranteed at *; grind) | grind

/-- All assignments of live entries to the two lists, in canonical order. -/
inductive Partition : List Evidence → Split → Prop
  | empty : Partition [] ([],[])
  | keep {xs a b} (e) : Partition xs (a,b) → Partition (e::xs) (e::a,b)
  | drop {xs a b} (e) : Partition xs (a,b) → Partition (e::xs) (a,e::b)

theorem partitions_exact (xs : List Evidence) (p : Split) :
    p ∈ partitions xs ↔ Partition xs p := by
  induction xs generalizing p with
  | nil =>
    simp only [partitions,List.mem_singleton]
    exact ⟨by rintro rfl; exact .empty, fun h => by cases h; rfl⟩
  | cons e xs ih =>
    simp only [partitions,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨⟨a,b⟩,h,rfl⟩ | ⟨⟨a,b⟩,h,rfl⟩)
      · exact .keep _ h
      · exact .drop _ h
    · intro h
      cases h with
      | keep _ h => exact Or.inl ⟨_,h,rfl⟩
      | drop _ h => exact Or.inr ⟨_,h,rfl⟩

def reports (s : Study) (t : Rule) (x : Frame) (p : Split) :=
  mark (result s t x.rows) ((partitions (ordered x)).map (trial s t x)) (trial s t x p)

/-- No missing joint withdrawal and no fabricated row. -/
theorem scenarios_exact (s : Study) (t : Rule) (x : Frame) (row : Scenario) :
    row ∈ explain s t x ↔
      ∃ p, Partition (ordered x) p ∧ reports s t x p = row := by
  simp [explain,List.mem_map,partitions_exact,reports]

def Preserves (s : Study) (t : Rule) (x : Frame) (p : Split) : Prop :=
  Meaning s t (removeFacts x.rows p.2) (result s t x.rows)

theorem preserves_iff (s : Study) (t : Rule) (x : Frame) (p : Split) (hp : s.p ≤ s.q) :
    Preserves s t x p ↔ (trial s t x p).2 = result s t x.rows := by
  have h := result_sound s t (removeFacts x.rows p.2) hp
  exact ⟨fun ok => unique h ok, fun eq => by
    unfold Preserves
    rw [← eq]
    exact h⟩

theorem scenario_sound (s : Study) (t : Rule) (x : Frame) (p : Split) (hp : s.p ≤ s.q) :
    (reports s t x p).retained = p.1.map Prod.fst ∧
    (reports s t x p).withdrawn = p.2.map Prod.fst ∧
    Meaning s t (removeFacts x.rows p.2) (reports s t x p).finding :=
  ⟨rfl,rfl,result_sound _ _ _ hp⟩

private theorem insert_perm (a : Evidence) (xs : List Evidence) :
    (insertFact a xs).Perm (a::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b xs ih =>
    rw [insertFact]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (.swap a b xs)

theorem ordered_perm (x : Frame) : (ordered x).Perm x.live := by
  unfold ordered
  induction x.live with
  | nil => exact List.Perm.refl _
  | cons a xs ih => exact (insert_perm a _).trans (ih.cons a)

private theorem split_by (withdraw : Evidence → Bool) (xs : List Evidence) :
    Partition xs (xs.filter (!withdraw ·),xs.filter withdraw) := by
  induction xs with
  | nil => exact .empty
  | cons a xs ih =>
    cases h : withdraw a
    · simpa [List.filter,h] using Partition.keep a ih
    · simpa [List.filter,h] using Partition.drop a ih

/-- Select any live IDs without assuming anything about their order. -/
theorem all_withdrawals (s : Study) (t : Rule) (x : Frame) (hp : s.p ≤ s.q)
    (withdraw : String → Bool) :
    ∃ row ∈ explain s t x, ∃ gone : List Evidence,
      gone.Perm (x.live.filter (fun f => withdraw f.1)) ∧
      row.withdrawn = gone.map Prod.fst ∧
      row.retained.Perm ((x.live.filter (fun f => !withdraw f.1)).map Prod.fst) ∧
      Meaning s t (removeFacts x.rows gone) row.finding := by
  let w : Evidence → Bool := fun f => withdraw f.1
  let p : Split := ((ordered x).filter (!w ·),(ordered x).filter w)
  refine ⟨reports s t x p,(scenarios_exact _ _ _ _).mpr ⟨p,split_by w _,rfl⟩,p.2,
    (ordered_perm x).filter w,rfl,?_,(scenario_sound s t x p hp).2.2⟩
  exact ((ordered_perm x).filter (!w ·)).map Prod.fst

theorem support_exactly (s : Study) (t : Rule) (x : Frame) (p : Split) (hp : s.p ≤ s.q) :
    (reports s t x p).minimalSupport = true ↔ Preserves s t x p ∧
      ∀ q, Partition (ordered x) q → q.1.Sublist p.1 → q.1 ≠ p.1 → ¬ Preserves s t x q := by
  simp only [fun q => preserves_iff s t x q hp]
  simp [reports,mark,trial,List.all_eq_true,partitions_exact,smaller]
  grind

theorem withdrawal_exactly (s : Study) (t : Rule) (x : Frame) (p : Split) (hp : s.p ≤ s.q) :
    (reports s t x p).minimalWithdrawal = true ↔ ¬ Preserves s t x p ∧
      ∀ q, Partition (ordered x) q → q.2.Sublist p.2 → q.2 ≠ p.2 → Preserves s t x q := by
  simp only [fun q => preserves_iff s t x q hp]
  simp [reports,mark,trial,List.all_eq_true,partitions_exact,smaller]
  grind

/-- The state and report at a prefix are independent of later events.
    This includes later corrections, withdrawals and failed announcements. -/
theorem prefix_run {s : Study} {t : Rule} {x last : Frame} {steps : List Step}
    (past future : List Value) (ok : run s t x (past ++ future) = some (steps,last)) :
    ∃ y, run s t x past = some (steps.take past.length,y) ∧
      run s t y future = some (steps.drop past.length,last) := by
  induction past generalizing x steps with
  | nil => exact ⟨x,rfl,ok⟩
  | cons e es ih =>
    cases hy : change s t x e with
    | none => simp [run,hy] at ok
    | some y =>
      cases hz : run s t y (es ++ future) with
      | none => simp [run,hy,hz] at ok
      | some pair =>
        obtain ⟨ss,z⟩ := pair
        simp [run,hy,hz] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨w,hw,hf⟩ := ih hz
        exact ⟨w,by simp [run,hy,hw],by simpa using hf⟩

/-- For any event in a successful replay, the report names the right event,
    gives a warranted verdict after it and judges announcements using only
    the preceding evidence. Explanation rows refer to that same prefix. -/
theorem event_sound {s : Study} {t : Rule} {x last : Frame} {steps : List Step}
    (hp : s.p ≤ s.q) (past future : List Value) (e : Value)
    (ok : run s t x (past ++ e::future) = some (steps,last)) :
    ∃ before after step, run s t x past = some (steps.take past.length,before) ∧
      change s t before e = some after ∧ steps[past.length]? = some step ∧
      step.event = (text e "id").getD "" ∧ Meaning s t after.rows step.finding ∧
      (∀ claim, announcement e = some claim →
        (step.justified = some true ↔ Meaning s t before.rows claim)) ∧
      (announcement e = none → step.justified = none) ∧
      (eventKind e = some "explain" →
        step.scenarios = some (explain s t before)) := by
  obtain ⟨before,pre,tail⟩ := prefix_run past (e::future) ok
  cases hc : change s t before e with
  | none => simp [run,hc] at tail
  | some after =>
    cases hr : run s t after future with
    | none => simp [run,hc,hr] at tail
    | some pair =>
      obtain ⟨ss,z⟩ := pair
      simp [run,hc,hr] at tail
      refine ⟨before,after,describe s t before after e,pre,hc,?_,rfl,
        result_sound _ _ _ hp,?_,?_,?_⟩
      · have head := congrArg List.head? tail.1
        simpa [List.head?_drop] using head.symm
      · intro claim h
        simp only [describe,h,Option.map_some,Option.some.injEq,beq_iff_eq]
        exact ⟨fun eq => eq.symm ▸ result_sound _ _ _ hp,
          fun wh => unique wh (result_sound _ _ _ hp)⟩
      · intro h; simp [describe,h]
      · intro h; simp [describe,h]

/-- Two investigations with the same beginning give identical answers up
    to that point, even when later observations contradict one another. -/
theorem no_hindsight {s : Study} {t : Rule} {x y z : Frame} {a b : List Step}
    (past left right : List Value)
    (hl : run s t x (past ++ left) = some (a,y))
    (hr : run s t x (past ++ right) = some (b,z)) :
    a.take past.length = b.take past.length := by
  obtain ⟨_,u,_⟩ := prefix_run past left hl
  obtain ⟨_,v,_⟩ := prefix_run past right hr
  exact congrArg Prod.fst (Option.some.inj (u.symm.trans v))

def introduces (e : Value) (id : String) : Prop :=
  text e "id" = some id ∧ (eventKind e = some "observe" ∨ eventKind e = some "correct")

def retires (e : Value) (id : String) : Prop :=
  (eventKind e = some "withdraw" ∨ eventKind e = some "correct") ∧
  (e.get "operation" >>= (text · "previous")) = some id

private theorem live_change {s : Study} {t : Rule} {x y : Frame} {e : Value} {i : String}
    (hi : text e "id" = some i) (h : change s t x e = some y) :
    (y.live.map Prod.fst).Sublist (i :: x.live.map Prod.fst) ∧
    ∀ id, id ∈ y.live.map Prod.fst ↔
      introduces e id ∨ (id ∈ x.live.map Prod.fst ∧ ¬ retires e id) := by
  simp [change,hi,guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,op,ho,k,hk,h⟩ := h
  split at h <;> simp [Option.bind_eq_some_iff] at h
  · obtain ⟨_,_,_,rfl⟩ := h
    exact ⟨.cons i (List.Sublist.refl _),by simp [introduces,retires,eventKind,ho,hk]⟩
  · obtain ⟨_,_,rfl⟩ := h
    exact ⟨.cons i (List.Sublist.refl _),by simp [introduces,retires,eventKind,ho,hk]⟩
  · rcases h with ⟨_,_,_,_,_,_,_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ <;>
      exact ⟨List.Sublist.refl _,by simp [introduces,retires,eventKind,ho,hk,hi,eq_comm]⟩
  · obtain ⟨old,hp,_,_,_,_,rfl⟩ := h
    refine ⟨.cons i (List.filter_sublist.map Prod.fst),?_⟩
    simp [introduces,retires,eventKind,ho,hk,hp,List.mem_map]
    grind
  · rcases h with ⟨old,hp,_,_,_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ <;>
      refine ⟨.cons_cons i (List.filter_sublist.map Prod.fst),?_⟩ <;>
      simp [introduces,retires,eventKind,ho,hk,hp,hi,List.mem_map] <;> grind

def Active (es : List Value) (id : String) : Prop :=
  ∃ past e future, es = past ++ e::future ∧ introduces e id ∧ ∀ f ∈ future, ¬retires f id

private theorem active_cons (e : Value) (es : List Value) (id : String) :
    Active (e::es) id ↔ Active es id ∨ (introduces e id ∧ ∀ f ∈ es, ¬retires f id) := by
  constructor
  · rintro ⟨(_|⟨a,as⟩),v,tail,h,hv,ht⟩
    · simp at h
      exact .inr (h.1.symm ▸ h.2.symm ▸ And.intro hv ht)
    · exact .inl ⟨as,v,tail,(List.cons.inj h).2,hv,ht⟩
  · rintro (⟨past,v,tail,rfl,hv,ht⟩|⟨he,hs⟩)
    · exact ⟨e::past,v,tail,rfl,hv,ht⟩
    · exact ⟨[],e,es,rfl,he,hs⟩

private theorem live_run {s : Study} {t : Rule} {x last : Frame} {steps : List Step}
    {es : List Value} {ids : List String} (names : es.mapM (text · "id") = some ids)
    (ok : run s t x es = some (steps,last)) :
    (last.live.map Prod.fst).Sublist (ids.reverse ++ x.live.map Prod.fst) ∧
    ∀ id, id ∈ last.live.map Prod.fst ↔
      Active es id ∨ (id ∈ x.live.map Prod.fst ∧ ∀ e ∈ es, ¬retires e id) := by
  induction es generalizing ids x steps with
  | nil =>
    simp at names
    simp [run] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [Active]
  | cons e es ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at names
    obtain ⟨i,hi,is,hids,rfl⟩ := names
    cases hy : change s t x e with
    | none => simp [run,hy] at ok
    | some y =>
      cases hz : run s t y es with
      | none => simp [run,hy,hz] at ok
      | some pair =>
        obtain ⟨ss,z⟩ := pair
        simp [run,hy,hz] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨sub,mem⟩ := ih hids hz
        obtain ⟨sub',mem'⟩ := live_change hi hy
        refine ⟨?_,fun id => ?_⟩
        · simpa using sub.trans (sub'.append_left is.reverse)
        · simp only [mem,mem',active_cons,List.forall_mem_cons]
          grind

/-- Only observations or corrections with no subsequent withdrawal or
    replacement can be live. Every such ID occurs exactly once. -/
theorem live_ids {s : Study} {t : Rule} {last : Frame} {steps : List Step}
    {ids : List String} (past future : List Value)
    (names : (past ++ future).mapM (text · "id") = some ids) (fresh : ids.Nodup)
    (ok : run s t (start s t) (past ++ future) = some (steps,last)) :
    ∃ x, run s t (start s t) past = some (steps.take past.length,x) ∧
      (x.live.map Prod.fst).Nodup ∧ ∀ id, id ∈ x.live.map Prod.fst ↔ Active past id := by
  obtain ⟨x,pre,_⟩ := prefix_run past future ok
  simp [List.mapM_append,Option.bind_eq_some_iff] at names
  obtain ⟨before,hb,after,_,rfl⟩ := names
  have unique := (List.sublist_append_left before after).nodup fresh
  obtain ⟨sub,mem⟩ := live_run hb pre
  simp [start] at sub
  exact ⟨x,pre,sub.nodup ((List.reverse_perm before).symm.nodup unique),by simpa [start] using mem⟩

#print axioms live_ids
#print axioms prefix_run
#print axioms no_hindsight
#print axioms all_withdrawals
#print axioms event_sound
#print axioms scenarios_exact
#print axioms scenario_sound
#print axioms support_exactly
#print axioms withdrawal_exactly
end Research

namespace Gate
open Research Document Named Reports Bindings Analysis

/-- Tie the prefix and dependency theorems to the actual UTF-8 request and
    accepted report. The initial and final conclusions are warranted even
    when there are no events. -/
theorem history {q a : String} (ok : Accepted q a)
    (op : (decode q >>= (·.get "op")) = some (.str "history")) :
    ∃ r s t events ids steps last initial final, read a = some r ∧
      decode q = some r.request ∧
      (r.request.get "problem" >>= Named.project) = some s ∧
      (r.request.get "rule" >>= rule) = some t ∧
      array r.request "events" = some events ∧
      events.mapM (text · "id") = some ids ∧ ids.Nodup ∧ s.p ≤ s.q ∧
      readSteps r.result = some steps ∧
      run s t (start s t) events = some (steps,last) ∧
      Work.allowed r.request last.spent = some () ∧
      text r.result "initial" = some initial ∧ Meaning s t s.rows initial ∧
      (r.result.get "current" >>= (·.get "decision") >>= conclusion) = some final ∧
      Meaning s t last.rows final := by
  obtain ⟨r,ha,hq,hv⟩ := bound ok
  have tag : r.op = "history" := by simpa [hq,(paired _ _ ha).2.1] using op
  simp only [valid,Bool.and_eq_true] at hv
  have h := hv.1.1
  simp [validate,tag,Option.isSome_iff_exists,Option.bind_eq_some_iff] at h
  obtain ⟨_,u,_,hp,s,hs,hb⟩ := h
  cases u
  simp [binary,tag,Option.bind_eq_some_iff] at hb
  obtain ⟨_,hv,t,ht,_,hh⟩ := hb
  simp [Research.history,guard,Option.bind_eq_some_iff] at hh
  obtain ⟨_,hi,es,he,ids,hids,hn,steps,last,hr,⟨_,hc⟩,hd,cur,hcur,⟨_,hcon⟩,_⟩ := hh
  have policy := policy_valid hs
  refine ⟨r,s,t,es,ids,steps,last,_,_,ha,hq,by rw [hp]; exact hs,
    by rw [hv]; exact ht,he,hids,hn,policy,hd,hr,hc,hi,result_sound _ _ _ policy,
    ?_,result_sound s t last.rows policy⟩
  simp [checkConclusion,guard,Option.bind_eq_some_iff] at hcon
  obtain ⟨d,hd',name,hname,eq⟩ := hcon
  simp [hcur,hd',hname,result,valuation,← eq]

#print axioms history
end Gate
