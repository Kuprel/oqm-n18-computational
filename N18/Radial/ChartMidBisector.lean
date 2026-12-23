import N18.Radial.ChartMidProjected

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

def bisect (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | n+1,l,r =>
    let m := (l+r)/2
    if p m then bisect p n m r else bisect p n l m

theorem bisect_ok (p : ℕ → Bool) (n l r : ℕ) (h : l < r) (a : l = 0 ∨ p l) :
    bisect p n l r < r ∧ (bisect p n l r = 0 ∨ p (bisect p n l r)) := by
  induction n generalizing l r with
  | zero => exact ⟨h,a⟩
  | succ n ih =>
    rw [bisect]

    split
    · next e => exact ih _ _ (by omega) (Or.inr e)
    · by_cases v : l < (l+r)/2
      · have b := ih l _ v a
        exact ⟨b.1.trans (by omega),b.2⟩
      · have t : (l+r)/2 = l := by omega
        rw [t]
        suffices bisect p n l l = l by rw [this]; exact ⟨h,a⟩
        clear ih
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [bisect]

          rw [show (l+l)/2 = l by omega]
          split <;> exact ih

def firstRay (f : ℕ → ℤ) (I : Span) :=
  bisect (fun j => decide (I.high ≤ f j - 4)) 12 0 4096

def lastRay (f : ℕ → ℤ) (I : Span) :=
  4096 - bisect (fun j => decide (f (4096-j) + 4 ≤ I.low)) 12 0 4096

variable {f : ℕ → ℤ} {I : Span} {x : ℝ}

theorem firstRay_ok (hf : ∀ i ≤ 4096, f i = beam i) (hx : I.Holds x) :
    firstRay f I < 4096 ∧ aim (firstRay f I) ≤ arccos x := by
  obtain ⟨hi,e⟩ : firstRay f I < 4096 ∧
      (firstRay f I = 0 ∨ decide (I.high ≤ f (firstRay f I) - 4)) :=
    bisect_ok _ _ _ _ (by decide) (.inl rfl)
  refine ⟨hi,?_⟩
  rcases e with e|e
  · simpa [e,aim] using arccos_nonneg x
  · have p := hx.2.trans (real_mono (of_decide_eq_true e))
    rw [hf _ hi.le,real_sub,show real 4 = 4*tick by simp [real,tick,div_eq_mul_inv]] at p
    have z : x ≤ cos (aim (firstRay f I)) := by
      linarith only [p,(abs_le.mp (beam_near hi.le)).2]
    have u := aim_mem hi.le
    exact (arccos_cos u.1 u.2).ge.trans (antitone_arccos z)

theorem lastRay_ok (hf : ∀ i ≤ 4096, f i = beam i) (hx : I.Holds x) :
    lastRay f I ≤ 4096 ∧ arccos x ≤ aim (lastRay f I) := by
  let g := fun j : ℕ => decide (f (4096-j) + 4 ≤ I.low)
  have h : lastRay f I ≤ 4096 := Nat.sub_le _ _
  obtain ⟨_,e⟩ := bisect_ok g 12 0 4096 (by decide) (.inl rfl)
  refine ⟨h,?_⟩
  rcases e with e|e
  · have q : lastRay f I = 4096 := congrArg (4096-·) e
    rw [q,aim]
    norm_num
    linarith only [arccos_le_pi x]
  · have p := (real_mono (show f (lastRay f I) + 4 ≤ I.low from
      of_decide_eq_true e)).trans hx.1
    rw [hf _ h,real_add,show real 4 = 4*tick by simp [real,tick,div_eq_mul_inv]] at p
    have z : cos (aim (lastRay f I)) ≤ x := by
      linarith only [p,(abs_le.mp (beam_near h)).1]
    have u := aim_mem h
    exact (antitone_arccos z).trans_eq (arccos_cos u.1 u.2)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
