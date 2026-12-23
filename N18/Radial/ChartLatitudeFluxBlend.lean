import N18.Radial.ChartLatitudeFluxWindow
import N18.Radial.ChartTinyArchVaneMatrix

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

open Arch.Directed

theorem blend_major {A : Set Table} {F G H : Table → ℝ} {u v r : ℝ}
    (hf : Major A F u) (hg : Major A G v) (hr : r ∈ Icc (0:ℝ) 1)
    (hh : ∀ x, H x ≤ (1-r)*F x+r*G x) :
    Major A H ((1-r)*u+r*v) := by
  obtain ⟨f,fi,fn,fl,fa⟩ := hf
  obtain ⟨g,gi,gn,gl,ga⟩ := hg
  have h0 := sub_nonneg.mpr hr.2
  refine ⟨fun x => (1-r)*f x+r*g x,(fi.const_mul _).add (gi.const_mul _),
    fun x => add_nonneg (mul_nonneg h0 (fn x)) (mul_nonneg hr.1 (gn x)),
    fun x hx => (hh x).trans (add_le_add (mul_le_mul_of_nonneg_left (fl x hx) h0)
      (mul_le_mul_of_nonneg_left (gl x hx) hr.1)),?_⟩
  rw [integral_add (fi.const_mul _) (gi.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left fa h0) (mul_le_mul_of_nonneg_left ga hr.1)

theorem blend_price (ps : List Offers.Patch) (r : ℝ) (i : Axis) (x : Table) :
    billAt (Bank.both r ps) i x =
      (1-r)*billAt (Bank.both 0 ps) i x + r*billAt (Bank.both 1 ps) i x := by
  simp only [billAt_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold Bank.both Bank.rule blend
  ring

/-- The geometry of the removed set is independent of the pricing interpolation.
Both endpoint estimates can therefore be used at the same time. -/
theorem FreeBound.blend {T : Tilt} {ps : List Offers.Patch} {r : ℝ}
    {u v w : Axis → ℝ}
    (hl : FreeBound T (Bank.both 0 ps) u) (hu : FreeBound T (Bank.both 1 ps) v)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, (1-r)*u i+r*v i ≤ w i) :
    FreeBound T (Bank.both r ps) w := by
  intro i
  refine (blend_major (hl i) (hu i) hr (fun x => (blend_price ps r i x).le)).widen ?_
  calc
    _ = T.c*((1-r)*u i+r*v i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp i) T.bias.1


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
