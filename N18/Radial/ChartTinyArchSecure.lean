import N18.Radial.ChartTinyArchInterior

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

def Hedge (w t v z : ℤ) (x : ℝ) :=
  safe t ((v:ℝ)*TinyNative.Delta.scale*x) ((w:ℝ)*TinyNative.Delta.scale) ((z:ℝ)*TinyNative.Delta.scale^2*x^2)

set_option maxHeartbeats 1000000 in
theorem secure {es : List Event} {p d m b r c l h v z w t : ℤ} {M B x : ℝ}
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hl : (l:ℝ) ≤ x) (hh : 0 < h → x ≤ (h:ℝ))
    (hs : 0 < Reserve.search c es p d m b r)
    (hk : ∀ g ∈ ledger w t c es p d m b, Protected l h v z g)
    (hm : (m:ℝ) ≤ M)
    (h₀ : Hedge w t v z x (max 0 ((m:ℝ)-c)) (max 0 ((m:ℝ)-c)) b)
    (hr : ∀ y : ℝ, (p:ℝ) ≤ y →
      2*y*M - B ≤ 2*y*m - b + (d:ℝ)*(y-p)^2 + flows y es) :
    Hedge w t v z x (max 0 (M-c)) (max 0 (M-c)) B := by
  have hw' : 0 ≤ (w:ℝ)*TinyNative.Delta.scale := mul_nonneg (by exact_mod_cast hw) scale_pos.le
  have hv' : 0 ≤ (v:ℝ)*TinyNative.Delta.scale*x :=
    mul_nonneg (mul_nonneg (by exact_mod_cast hv) scale_pos.le) hx
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  induction es generalizing p d m b r with
  | nil =>
    rw [Reserve.search] at hs
    have hd : d = 0 := by split at hs <;> omega
    simp only [hd,Int.cast_zero,zero_mul,add_zero,flows,List.map_nil,List.sum_nil] at hr
    obtain ⟨e,f⟩ := last_price hm hr
    rw [e]
    exact widen ht' hv' hw' (le_max_left ..) le_rfl f h₀
  | cons e es ih =>
    rw [Reserve.search] at hs
    split at hs
    case isFalse => omega
    rename_i he
    have hp : (p:ℝ) ≤ e.p := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at he
      exact_mod_cast he.1.1.1
    rw [ledger] at hk
    simp only [List.forall_mem_cons] at hk
    have ha := protects hx hl hh hk.1
    have hb := protects hx hl hh hk.2.1
    have ht := hk.2.2
    have hflow (y : ℝ) : flows y (e::es) = (e.d:ℝ)*(max 0 (y-e.p))^2+flows y es :=
      by simp [flows,surge]
    rcases le_or_gt ((m:ℝ)+d*((e.p:ℝ)-p)) M with h₁|h₁
    · refine ih hs ht (by exact_mod_cast h₁) ?_ ?_
      · simpa only [Hedge,Int.cast_max,Int.cast_zero,Int.cast_sub] using hb
      intro y hy
      have u := hr y (hp.trans hy)
      rw [hflow,max_eq_right (sub_nonneg.mpr hy)] at u
      push_cast
      linarith only [u]
    push_cast at ha hb
    refine interior_price ht' hv' hw' hp hm h₁ ?_ h₀ ha hb
    intro y hy hy'
    have u := hr y hy
    rw [hflow,max_eq_left (sub_nonpos.mpr hy'),Credit.future_zero hs hy'] at u
    simpa using u

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
