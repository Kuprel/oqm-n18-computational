import N18.Radial.ChartTinyArchGuard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

theorem last_price {p m M b B : ℝ} (hm : m ≤ M)
    (h : ∀ x : ℝ, p ≤ x → 2*x*M-B ≤ 2*x*m-b) :
    M = m ∧ b ≤ B := by
  have e : M = m := by
    refine le_antisymm ?_ hm
    by_contra! lt
    let x := max p ((B-b+1)/(2*(M-m)))
    have hx : B-b+1 ≤ x*(2*(M-m)) :=
      (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr lt))).mp (le_max_right ..)
    linarith only [hx,h x (le_max_left ..)]
  have g := h p le_rfl
  rw [e] at g
  exact ⟨e,by linarith only [g]⟩

set_option maxHeartbeats 800000 in
theorem interior_price {D V W Z m M p q d b c B : ℝ}
    (hd : 0 ≤ D) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (hp : p ≤ q) (hm : m ≤ M) (hk : M < m+d*(q-p))
    (h : ∀ x : ℝ, p ≤ x → x ≤ q → 2*x*M-B ≤ 2*x*m-b + d*(x-p)^2)
    (h₀ : safe D V W Z (max 0 (m-c)) (max 0 (m-c)) b)
    (h₁ : safe D V W Z (max 0 (m-c)) (max 0 (m+d*(q-p)-c)) (b+p*(d*(q-p))))
    (h₂ : safe D V W Z (max 0 (m+d*(q-p)-c)) (max 0 (m+d*(q-p)-c))
      (b+(q+p)*(d*(q-p)))) :
    safe D V W Z (max 0 (M-c)) (max 0 (M-c)) B := by
  let a := (M-m)/(d*(q-p))
  have hg : 0 < d*(q-p) := by linarith only [hm,hk]
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hm) hg.le
  have ha' : a ≤ 1 := (div_le_iff₀ hg).mpr (by linarith only [hk])
  have ea : a*(d*(q-p)) = M-m := div_mul_cancel₀ _ hg.ne'
  have eq : M = m+a*(d*(q-p)) := by linarith only [ea]
  have hn := sub_nonneg.mpr ha'
  have hx := mul_nonneg ha (sub_nonneg.mpr hp)
  have hy := mul_nonneg hn (sub_nonneg.mpr hp)
  have hc := h (p+a*(q-p)) (by linarith only [hx]) (by linarith only [hy])
  rw [eq] at hc
  refine widen hd hv hw (le_max_left ..) ?_ ?_ (interpolate ha ha' h₀ h₁ h₂)
  · refine max_le (add_nonneg (mul_nonneg hn (le_max_left ..))
      (mul_nonneg ha (le_max_left ..))) ?_
    linarith only [ea,mul_le_mul_of_nonneg_left (le_max_right 0 (m-c)) hn,
      mul_le_mul_of_nonneg_left (le_max_right 0 (m+d*(q-p)-c)) ha]
  linarith only [hc]

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
