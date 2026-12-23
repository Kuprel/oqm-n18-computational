import N18.Radial.ChartTinyArchGlowLever
import N18.Radial.ChartTinyDeltaLumen

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Light
open Arch.Directed

def aligned (g : Base) (B : Panel) (l u : ℚ) :=
  Lumen.update g (directions B) l u (meters g B l u)

def ceiling (g : Base) (B : Panel) (l u : ℚ) (j : Fin 3) :=
  rat (Quick.up ((Glow.glazed g B l u).e.mass.get j))

def allowance (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :=
  billable B (positionAt g B l u) i.1 * ceiling g B l u i.2.2

theorem cap_min (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :
    (aligned g B l u).cap i = min ((meters g B l u).cap i) (allowance g B l u i) := by
  have e : Envelope.height (meters g B l u).caps i.1 = billable B (positionAt g B l u) i.1 := by
    rw [billed,make,collected (billable_nn B _)]
  simp only [aligned,Lumen.update,Envelope.cap,Native.get_ofFn,e,allowance]
  rw [mul_min_of_nonneg _ _ (billable_nn ..)]
  rfl

theorem ceiling_ge (g : Base) (B : Panel) (l u : ℚ) (j : Fin 3) :
    (Glow.glazed g B l u).e.mass.get j ≤ ceiling g B l u j :=
  Fleet.le_up _

theorem allowance_nn (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :
    0 ≤ allowance g B l u i := by
  refine mul_nonneg (billable_nn ..) (le_trans ?_ (ceiling_ge ..))
  rw [Glow.checks]
  exact mul_nonneg (Glow.weight_pos _ _ (Glow.tune_pos _) _).le (amount_nn ..)

theorem aligned_nn (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :
    0 ≤ (aligned g B l u).cap i := by
  rw [cap_min]
  exact le_min (meter_nn ..) (allowance_nn ..)

end Light
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
