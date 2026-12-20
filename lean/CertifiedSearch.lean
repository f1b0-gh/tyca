import Gate

namespace Gate
open Analysis Named Document

def terms (v : Value) : Option Rule := do
  let items ← Reports.array v "terms"
  rule (.arr (← items.mapM (·.get "term")))

def charges (s : Study) : List Nat :=
  let size := 2^s.field.length
  [size,(s.rows.filter eligible).length] ++
    Work.visitCosts (words [0,1,2] s.field.length) (candidates s "search") false 1 size

private theorem funded {s : Study} {r : Record} (op : r.op = "search")
    (ok : Work.binary r s = some ()) :
    ∃ fuel left, nat r.request "budget" = some fuel ∧ Work.pay fuel (charges s) = some left := by
  simp [Work.binary,op,Work.allowed,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,fuel,hf,cost,_⟩ := ok
  refine ⟨fuel,fuel - (charges s).sum,hf,?_⟩
  rw [Work.exact_budget,Work.charge,ite_eq_left]
  simpa [charges,Nat.add_assoc] using cost

private theorem listed {s : Study} {r : Record} (op : r.op = "search")
    (ok : Bindings.binary r s = some ()) :
    terms r.result = some (candidates s "search") := by
  simp [Bindings.binary,op,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,h₁,_,h₂,_,h₃,ts,h₄,eq,_⟩ := ok
  simp [terms,Reports.array,h₁,h₂,h₃,h₄,eq]

/-- Every admissible binary term is listed exactly when it passes and
    no proper generalisation passes. The prescribed work fits the budget
    of the original request, including the case and truth-table charges. -/
theorem exhaustive {q a : String} (ok : Accepted q a)
    (op : (decode q >>= (·.get "op")) = some (.str "search")) :
    ∃ r s ts fuel left, read a = some r ∧ decode q = some r.request ∧
      (r.request.get "problem" >>= Named.project) = some s ∧
      terms r.result = some ts ∧ nat r.request "budget" = some fuel ∧
      Work.pay fuel (charges s) = some left ∧
      ∀ t, t ∈ ts ↔ t ∈ words [0,1,2] s.field.length ∧
        passes s.p s.q s.k (counts s.rows [t]) = true ∧
        ∀ g ∈ words [0,1,2] s.field.length, proper g t = true →
          passes s.p s.q s.k (counts s.rows [g]) = false := by
  obtain ⟨r,ha,hq,hv⟩ := bound ok
  have tag : r.op = "search" := by simpa [hq,(paired _ _ ha).2.1] using op
  simp only [valid,Bool.and_eq_true] at hv
  have h := hv.1.1
  simp [validate,tag,Option.isSome_iff_exists,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,hp,s,hs,hb⟩ := h
  simp [binary,tag,Option.bind_eq_some_iff] at hb
  obtain ⟨⟨_,hw⟩,⟨_,hl⟩,_⟩ := hb
  obtain ⟨fuel,left,hf,hpay⟩ := funded tag hw
  exact ⟨r,s,_,fuel,left,ha,hq,by rw [hp]; exact hs,listed tag hl,hf,hpay,
    fun t => minimal_iff _ _ t⟩

#print axioms exhaustive
end Gate
