import N18.Radial.ChartTinyDeltaEvents
import N18.Radial.ChartTinyLinear

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


/-- The truncated quadratic associated to a single density change. -/
def surge (x : ℝ) (e : Event) := (e.d:ℝ)*(max 0 (x-e.p))^2

def flows (x : ℝ) (es : List Event) := (es.map (surge x)).sum

theorem charge_bound {x y : ℤ} (h : 0 ≤ TinyNative.Delta.charge x y) :
    0 ≤ y ∧ x ≤ TinyNative.Delta.charge x y * y := by
  unfold TinyNative.Delta.charge at h ⊢
  split
  · next e =>
    have g := Int.ediv_mul_add_emod (x+y-1) y
    have v := Int.emod_lt_of_pos (x+y-1) e
    omega
  next e =>
    split
    · next z =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at z
      simp [z.1,z.2]
    · next z =>
      rw [if_neg e,if_neg z] at h
      omega

def stage (p d b : ℤ) : Ledger.Row := ⟨d,p,1,(b:ℝ)-p⟩

theorem stage_excess (x : ℝ) (p d b : ℤ) :
    (stage p d b).excess x =
      (d:ℝ)*(max 0 (x-p))^2 - (d:ℝ)*(max 0 (x-b))^2 := by
  simp [stage,Ledger.Row.excess,gain,sub_sub_sub_cancel_right,mul_sub]

theorem search_bound {es : List Event} {p d m b r : ℤ}
    (h : 0 < search es p d m b r) : r ≤ search es p d m b r := by
  induction es generalizing p d m b r with
  | nil => rw [search] at h ⊢; split <;> omega
  | cons e es ih =>
    rw [search] at h ⊢
    split
    · next e =>
      rw [if_pos e] at h
      exact (le_max_left ..).trans (ih h)
    · next e => rw [if_neg e] at h; omega

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
