import N18.Radial.ChartTinyArchCredit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

theorem reserve_bound {c : ℤ} {es : List Event} {p d m b r : ℤ}
    (h : 0 < Reserve.search c es p d m b r) :
    r ≤ Reserve.search c es p d m b r := by
  induction es generalizing p d m b r with
  | nil =>
    rw [Reserve.search] at h ⊢
    split <;> omega
  | cons e es ih =>
    rw [Reserve.search] at h ⊢
    split
    · next he =>
      rw [if_pos he] at h
      exact (le_max_left ..).trans (ih h)
    · next he => rw [if_neg he] at h; omega

theorem future_zero {c : ℤ} {es : List Event} {p d m b r : ℤ}
    (h : 0 < Reserve.search c es p d m b r) {x : ℝ} (hx : x ≤ p) :
    flows x es = 0 := by
  induction es generalizing p d m b r with
  | nil => simp [flows]
  | cons e es ih =>
    rw [Reserve.search] at h
    split at h
    · next he =>
      have hp : p ≤ e.p := of_decide_eq_true
        ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp he).1).1).1
      have hz : x ≤ e.p := hx.trans (Int.cast_le.mpr hp)
      rw [show flows x (e::es) = surge x e + flows x es by simp [flows],ih h hz]
      simp [surge,max_eq_left (sub_nonpos.mpr hz)]
    · omega

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
