import Temporal
import DY.Trace.Basic

/-! An optional bridge from accepted DTYCA documents to DyLean's actual
    prefix order. A trace entry is one decoded JSON event. -/
namespace HistoryTrace
open Research Document Named Reports Analysis

abbrev Log := DY.Trace Value
def events (tr : Log) := tr.toArray.toList

theorem replay_prefix {s : Study} {t : Rule} {steps : List Step} {last : Frame}
    {short long : Log} (le : short ≤ long)
    (ok : run s t (start s t) (events long) = some (steps,last)) :
    ∃ before, run s t (start s t) (events short) =
      some (steps.take short.length,before) := by
  have cut : (events long).take short.length = events short := by
    have h := congrArg events (DY.Trace.prefix_length_of_le short long le)
    simpa [events,DY.Trace.prefix] using h
  have split : events short ++ (events long).drop short.length = events long := by
    conv => lhs; lhs; rw [← cut]
    exact List.take_append_drop _ _
  rw [← split] at ok
  obtain ⟨before,pre,_⟩ := prefix_run _ _ ok
  exact ⟨before,by simpa [events,DY.Trace.length] using pre⟩

/-- Two successful continuations of a common DyLean trace agree on every
    earlier step, including announcements and evidence dependencies. -/
theorem common_prefix {s : Study} {t : Rule} {a b : List Step} {x y : Frame}
    {past left right : Log} (hl : past ≤ left) (hr : past ≤ right)
    (l : run s t (start s t) (events left) = some (a,x))
    (r : run s t (start s t) (events right) = some (b,y)) :
    a.take past.length = b.take past.length := by
  obtain ⟨_,u⟩ := replay_prefix hl l
  obtain ⟨_,v⟩ := replay_prefix hr r
  exact congrArg Prod.fst (Option.some.inj (u.symm.trans v))

/-- The extension order operates on events extracted from the original
    request, and the step prefix is taken from the accepted report. -/
theorem checked_prefix {q a : String} (ok : Gate.Accepted q a)
    (op : (decode q >>= (·.get "op")) = some (.str "history")) :
    ∃ r s t, ∃ tr : Log, ∃ steps, read a = some r ∧ decode q = some r.request ∧
      (r.request.get "problem" >>= Named.project) = some s ∧
      (r.request.get "rule" >>= rule) = some t ∧
      array r.request "events" = some (events tr) ∧ readSteps r.result = some steps ∧
      ∀ short : Log, short ≤ tr → ∃ before,
        run s t (start s t) (events short) = some (steps.take short.length,before) := by
  obtain ⟨r,s,t,es,_,steps,last,_,_,ha,hq,hs,ht,he,_,_,_,hd,hr,_⟩ := Gate.history ok op
  let tr : Log := ⟨es.toArray⟩
  have e : events tr = es := by simp [events,tr]
  refine ⟨r,s,t,tr,steps,ha,hq,hs,ht,by rw [e]; exact he,hd,?_⟩
  intro short le
  exact replay_prefix le (last := last) (by rw [e]; exact hr)

#print axioms replay_prefix
#print axioms common_prefix
#print axioms checked_prefix
end HistoryTrace
