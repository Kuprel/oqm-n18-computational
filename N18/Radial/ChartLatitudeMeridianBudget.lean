import N18.Radial.ChartLatitudeMeridianIteration
import N18.Radial.ChartTinyArchDual

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch

open Pole

/-- Any nonnegative price multiplier for one size bound is admissible. -/
def offered (b : Bool) (m : Axis → ℚ) (a : Axis → ℚ) (v : ℚ) :=
  let x := max 0 v
  x * quota b + TinyNative.sum fun j =>
    max 0 (a j - x * TinyNative.Delta.tariff Pole.tariff b j.1) * m j

def best (b : Bool) (m : Axis → ℚ) (a : Axis → ℚ) :=
  let qs := Current.axes.filterMap fun i =>
    let z := TinyNative.Delta.tariff Pole.tariff b i.1
    if z = 0 ∨ m i = 0 then none else some (a i / z,z*m i)
  probePrice (qs.mergeSort fun x y => x.1 ≥ y.1) (quota b)

def quotes (U : TinyNative.Cells) (m : Axis → ℚ) :=
  (TinyNative.tabulate fun i =>
    min (offered false m (U i) (best false m (U i)))
        (offered true m (U i) (best true m (U i)))).get

theorem offered_ok {A : Set Table} {K : Bank.Rates} {d : Table → ℝ}
    {m a : Axis → ℚ} {i : Axis} (ha : Obstruction K d A)
    (hu : ∀ j, K i j ≤ (a j:ℝ)) (hm : ∀ j, masses A j ≤ (m j:ℝ))
    (b : Bool) (v : ℚ) :
    Tiny.quote K (masses A) i ≤ (offered b m a v:ℝ) := by
  let x := max 0 v
  have hx : 0 ≤ (x:ℝ) := Rat.cast_nonneg.mpr (le_max_left ..)
  have h := ha.cap hm (fun j => (a j:ℝ)) b hx
  refine (sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_right (hu j) (masses_nn A j))).trans (h.trans ?_)
  rw [offered, Native.sum_eq, Rat.cast_add, Rat.cast_mul, Rat.cast_sum]
  refine le_of_eq (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_))
  · cases b <;> simp [x,sizeLimit,quota]
  intro j _
  simp only [x,Rat.cast_mul,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,tariff_exact]

theorem quotes_ok {A : Set Table} {K : Bank.Rates} {d : Table → ℝ}
    {U : TinyNative.Cells} {m : Axis → ℚ} (ha : Obstruction K d A)
    (hu : ∀ i j, K i j ≤ (U i j:ℝ)) (hm : ∀ j, masses A j ≤ (m j:ℝ))
    (i : Axis) : Tiny.quote K (masses A) i ≤ (quotes U m i:ℝ) := by
  rw [quotes,Native.get_eq,Rat.cast_min]
  exact le_min (offered_ok ha (hu i) hm _ _) (offered_ok ha (hu i) hm _ _)

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
