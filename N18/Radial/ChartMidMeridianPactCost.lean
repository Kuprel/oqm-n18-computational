import N18.Radial.ChartMidMeridianParkPaidAt
import N18.Radial.ChartMidMeridianPact

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open Pact
open Quick

def piece (g : Base) (r : TinyNative.Delta.Rates) (B : Patch) : Piece :=
  (sheet g r B,B.F.n)

theorem due_eq (a : Meter.Rate) (s : Meter.Grid) :
    Bill.due a (Bill.ready s) = Meter.due a s := by
  simp only [Bill.due,Meter.due,Bill.price_eq]

theorem scale (x : ℤ) (n : ℕ) :
    rat x * (1/(2:ℚ)^n) ≤ rat (Quick.upDiv x (2^n)) := by
  have h := Arch.Fleet.upDiv_ge x (by positivity : (0:ℤ) < 2^n)
  have e : (x:ℚ) ≤ (Quick.upDiv x (2^n):ℚ) * 2^n := by exact_mod_cast h
  unfold rat
  rw [← mul_div_assoc,mul_one,div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℚ) < 2^n)).mpr e)
    Arch.Fleet.radix_q.le

theorem price (g : Base) (r : TinyNative.Delta.Rates) (v : Meter.Grid) (B : Patch) :
    max 0 ((B.estimate g r).quote (Details.values v)) * (B.estimate g r).angle ≤
      rat (premium (Bill.ready v) (piece g r B)) := by
  simp only [premium,piece,due_eq]
  refine le_trans ?_ (scale _ _)
  have t : Monotone rat := fun _ _ e => Arch.Fleet.rat_mono e
  rw [t.map_max,Arch.Fleet.rat_zero]
  have a := max_le_max (le_refl (0:ℚ)) (Details.invoice_patch B v g)
  exact mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 1/(2:ℚ)^B.F.n)

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
end
end N18.Interpolation.LabelLaw.Ball
