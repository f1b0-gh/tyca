import Wire

/-! The specification of the answer itself is single-valued. In particular
    neither uncertain support nor an empty field can license incompatible
    truth verdicts. Existence for byte slices follows from the Rust proof. -/
namespace Wire
open Analysis

theorem decision_unique {rs : List Row} {t : Rule} {p q k a b : Nat}
    (eligible : ∀ r ∈ rs, Analysis.eligible r = true)
    (ha : JustifiedFor rs t p q k a) (hb : JustifiedFor rs t p q k b) : a = b := by
  by_cases low : ∃ fs, Compatible rs fs ∧ (counts fs t).2 < k
  · by_cases high : ∃ fs, Compatible rs fs ∧ k ≤ (counts fs t).2
    · exact (ha.2.1.mpr ⟨low,high⟩).trans (hb.2.1.mpr ⟨low,high⟩).symm
    · have h : ∀ fs, Compatible rs fs → (counts fs t).2 < k :=
        fun fs hf => Nat.lt_of_not_ge (fun ge => high ⟨fs,hf,ge⟩)
      exact (ha.1.mpr h).trans (hb.1.mpr h).symm
  have supported : ∀ fs, Compatible rs fs → k ≤ (counts fs t).2 :=
    fun fs hf => Nat.le_of_not_gt (fun lt => low ⟨fs,hf,lt⟩)
  obtain ⟨fs,hf,_⟩ := (support_exact eligible t).1
  obtain ⟨v,hv,_⟩ := DTYCA.unique_verdict (binaryClaim rs t p q k) ⟨fs,hf⟩
  obtain ⟨ap,ar,au⟩ := ha.2.2 supported
  obtain ⟨bp,br,bu⟩ := hb.2.2 supported
  cases v with
  | proved => exact (ap.mpr hv).trans (bp.mpr hv).symm
  | refuted => exact (ar.mpr hv).trans (br.mpr hv).symm
  | underdetermined => exact (au.mpr hv).trans (bu.mpr hv).symm
  | inapplicable => exact (hv trivial).elim

theorem answer_unique (input : List Nat) {a b : Nat}
    (ha : Accepts input a) (hb : Accepts input b) : a = b := by
  match input with
  | [] | [_] | [_,_] => exact ha.trans hb.symm
  | p :: q :: k :: bs =>
    simp only [Accepts,Response] at ha hb
    split at ha <;> rename_i shape
    · rw [ite_eq_left shape] at hb
      exact ha.trans hb.symm
    · rw [ite_eq_right shape] at hb
      split at ha <;> rename_i outside
      · rw [ite_eq_left outside] at hb
        exact ha.trans hb.symm
      · rw [ite_eq_right outside] at hb
        have valid : ∀ x ∈ bs, x < 9 := by
          intro x hx
          have h : x ≤ 9 := by
            apply Nat.le_of_not_gt
            intro bad
            exact shape (Or.inr (Or.inr (Or.inr (fun all => Nat.not_le_of_lt bad (all x hx)))))
          exact Nat.lt_of_le_of_ne h (fun eq => outside (eq ▸ hx))
        exact decision_unique (eligible_rows valid 0) ha hb

#print axioms decision_unique
#print axioms answer_unique
end Wire
