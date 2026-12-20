import EdgeOrder

/-! Exact specification of the descending Rust traversal. A missing or
    out-of-range endpoint can never match an unsigned total. -/
namespace EdgeCheck

def safe (v : Int) := -(2^80) ≤ v ∧ v ≤ 2^80
instance (v : Int) : Decidable (safe v) := by unfold safe; infer_instance

def expected (base : List Int) (i j : Nat) : Option Int := do
  let a ← base[i]?
  let b ← base[j]?
  guard (safe a ∧ safe b)
  return a + b

def prior (base : List Int) (n : Nat) :=
  (Refit.layout base.length n).map fun e => expected base e.1 e.2

def partialRow (base : List Int) (i stride : Nat) :=
  (Refit.strideRow i stride).map (expected base i)

def consumed (edges : List Int) (k : Nat) := (edges.take k).map some

def state (base edges : List Int) (i stride k : Nat) :=
  prior base i ++ partialRow base i stride = consumed edges k

theorem start (base edges : List Int) (i k : Nat) :
    prior base (i+1) = consumed edges k ↔ state base edges i (base.length/2) k := by
  simp [state,prior,Refit.layout,List.range_succ,partialRow,Function.comp_def]

theorem finish (base edges : List Int) (i k : Nat) :
    state base edges i 0 k ↔ prior base i = consumed edges k := by
  simp [state,partialRow,Refit.strideRow]

theorem skip {i s : Nat} (base edges : List Int) (k : Nat) (nz : s ≠ 0) (setBit : i &&& s ≠ 0) :
    state base edges i s k ↔ state base edges i (s/2) k := by
  unfold state partialRow
  rw [Refit.strideRow,ite_eq_right nz,ite_eq_right setBit,List.append_nil]

theorem out {i s : Nat} (base edges : List Int) (nz : s ≠ 0) (unset : i &&& s = 0) :
    ¬ state base edges i s 0 := by
  unfold state partialRow
  rw [Refit.strideRow,ite_eq_right nz,ite_eq_left unset]
  simp [consumed]

theorem compareLast {i s k : Nat} (base edges : List Int) {v : Int} (nz : s ≠ 0)
    (unset : i &&& s = 0) (ev : edges[k]? = some v) :
    state base edges i s (k+1) ↔
      state base edges i (s/2) k ∧ expected base i (i ||| s) = some v := by
  obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp ev
  unfold state partialRow consumed
  rw [Refit.strideRow,ite_eq_right nz,ite_eq_left unset,List.take_succ_eq_append_getElem hk,
      List.map_append,List.map_append,← List.append_assoc]
  simp only [List.map_cons,List.map_nil]
  constructor
  · intro h
    obtain ⟨a,b⟩ := List.append_inj' h (by simp)
    exact ⟨a,by simpa using b⟩
  · rintro ⟨a,b⟩
    rw [a,b]

theorem missing {base edges : List Int} {i s k : Nat} (nz : s ≠ 0)
    (unset : i &&& s = 0) (bound : k ≤ edges.length) (bad : base.length ≤ i ||| s) :
    ¬ state base edges i s k := by
  cases k with
  | zero => exact out _ _ nz unset
  | succ k =>
    have hk : k < edges.length := bound
    rw [compareLast _ _ nz unset (List.getElem?_eq_getElem hk)]
    simp [expected,List.getElem?_eq_none bad]

theorem empty_iff {base edges : List Int} {k : Nat} (bound : k ≤ edges.length) :
    prior base 0 = consumed edges k ↔ k = 0 := by
  constructor
  · intro h
    have len := congrArg List.length h
    simp [prior,Refit.layout,consumed,Nat.min_eq_left bound] at len
    omega
  · rintro rfl
    simp [prior,Refit.layout,consumed]

theorem exact_totals {n : Nat} {base edges : List Int}
    (size : base.length = 2^n) (bound : ∀ x ∈ base, safe x) :
    prior base base.length = consumed edges edges.length ↔
    Refit.totals n (Refit.readCounts base) = edges := by
  have eq : prior base base.length = (Refit.totals n (Refit.readCounts base)).map some := by
    unfold prior Refit.totals
    rw [size,List.map_map]
    apply List.map_inj_left.mpr
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Refit.layout_bounds h
    rw [← size] at hi hj
    simp [expected,guard,Refit.readCounts,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      bound _ (List.getElem_mem hi),bound _ (List.getElem_mem hj)]
  rw [eq]
  simp [consumed,List.map_inj_right]

/-- Success supplies its own bounds at the endpoints. No assumption
    about the order used to construct the candidate table is needed. -/
theorem accepted {n : Nat} {base edges : List Int} (size : base.length = 2^n)
    (ok : prior base base.length = consumed edges edges.length) :
    Refit.totals n (Refit.readCounts base) = edges := by
  unfold prior consumed at ok
  rw [size,List.take_length] at ok
  have recover (e : Nat × Nat) (he : e ∈ Refit.layout (2^n) (2^n)) :
      expected base e.1 e.2 =
      some (Refit.readCounts base e.1 + Refit.readCounts base e.2) := by
    have mem : expected base e.1 e.2 ∈ (Refit.layout (2^n) (2^n)).map (fun x => expected base x.1 x.2) := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [ok] at mem
    obtain ⟨v,_,hv⟩ := List.mem_map.mp mem
    symm at hv
    simp [expected,guard,Option.bind_eq_some_iff] at hv
    obtain ⟨x,hx,y,hy,hs,_⟩ := hv
    simp [Refit.readCounts,expected,guard,hx,hy,hs.1,hs.2]
  have maps := List.map_congr_left recover
  rw [maps] at ok
  have final : (Refit.totals n (Refit.readCounts base)).map some = edges.map some := by
    rw [Refit.totals,List.map_map]; exact ok
  simpa [List.map_inj_right] using final

#print axioms exact_totals
#print axioms accepted
end EdgeCheck
