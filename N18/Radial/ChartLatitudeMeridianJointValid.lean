import N18.Radial.ChartLatitudeMeridianJoint
import N18.Radial.ChartLatitudeMeridianFrontStop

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
namespace Grid.Joint
open Pole

def Valid (Q : Scenario) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (w : Axis → ℚ) (K : Bank.Rates) (A : Set Table) (s : Route.State) : Prop :=
  (∀ i, masses A i ≤ (s.bound.get i:ℝ)) ∧
  Main.Valid Q g r w d.ss d.u (Tiny.quote K (masses A)) s.main ∧
  Side.Valid (Tiny.quote K (masses A)) (Meter.arrange (sheets g r d.leg)) s.aside

theorem init {Q : Scenario} {K : Bank.Rates} {A : Set Table}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}
    (hv : d.valid = true)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A) :
    Valid Q g r d w K A (Route.start Wing.capacity (stored g r d)) := by
  refine ⟨?_,?_,Side.init _ _⟩
  · intro i
    simp only [Route.start,Vault.initial,Native.get_eq]
    exact initialMass_ok ha i
  simp only [Route.start,stored,Balance.cache,freeze,bookFor,List.map_map]
  exact Main.init ((Bool.and_eq_true _ _).mp hv).1

theorem priced {K : Bank.Rates} {A : Set Table} {f : Table → ℝ}
    {U : TinyNative.Cells} {m : Axis → ℚ}
    (ha : Obstruction K f A)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ)) (hm : ∀ i, masses A i ≤ (m i:ℝ)) :
    ∀ i, Tiny.quote K (masses A) i ≤ ((Vault.quotes Pole.tariff U m).get i:ℝ) :=
  quotes_ok ha hb hm

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
