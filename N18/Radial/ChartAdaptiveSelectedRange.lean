import N18.Radial.ChartAdaptiveSelectedPrices
import N18.Radial.ChartFirstSelected

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.Sector
open Mesh Batch Chart.Lattice Fixed.Series Chart.Series
open Curvature Threshold N18.Interpolation.LabelLaw.Ball.Offers

set_option maxHeartbeats 1500000

def Small : Prop :=
  ∀ {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1),
    1/200 < bias p → ∀ E, Shape E → Offers.paid hp hq ht E

theorem bottom : Bottoms innerLast high (3/50) highPairs (1/10) := by
  have h := Adaptive.lower Engine.inner innerLastComplete
  rw [show rad 100000 = 1/10 by norm_num [rad]] at h
  simpa only [innerEngine,Rat.cast_div,Rat.cast_ofNat] using h

theorem large (f : First.Selected) (m : InnerNodes) (pr : Prices)
    {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : 1/200 < bias p) : Larger (Offers.paid hp hq ht) := by
  have hc : bias p ∈ Icc (0:ℝ) (3/50) := by
    unfold bias
    constructor <;> linarith
  have hc' : bias p ∈ Icc (rad 0) (rad 60000) := by
    norm_num [rad]
    exact hc
  have M : Model highPairs (bias p/(3/50)) (required hp hq (tilt t ht))
      (surface high (3/50) (bias p) t) := inner_model hp hq ht
  refine ⟨f.paid hp hq ht hb,?_,?_,?_⟩
  · intro E hr hs
    apply Offers.paid_of_meets hr
    rcases le_total (NorthSize.q E) (17/200) with e|e
    · exact holds innerLow_valid ht hc' hb pr.low M ⟨hs.1,e⟩
    · exact holds innerMid_valid ht hc' hb pr.mid M ⟨e,hs.2⟩
  · intro E hr hs
    apply Offers.paid_of_meets hr
    exact m.valid.holds ht M (fun k => Middle.InnerGrid.bound ht k hc) hs
  · intro E hr hs
    apply Offers.paid_of_meets hr
    exact bottom.holds innerLast_valid ht hc' M (by linarith only [hs.1])

theorem inner (small : Small) (f : First.Selected) (m : InnerNodes) (pr : Prices)
    {p : ℝ} (lo : 201/400 < p) (hi : p ≤ 53/100) : Quantum.ProjectiveOneBit p := by
  have hp : 1/2 ≤ p := by linarith
  have hb : 1/200 < bias p := by unfold bias; linarith
  apply Offers.projective_of_tested hp hi
  intro s hs w
  exact by_size (small hp hi hs hb) (large f m pr hp hi hs hb) _
    (region_regular (demand_covariant hp hi) s hs w)

theorem through535 (small : Small) (f : First.Selected) (m : InnerNodes) (pr : Prices)
    (outer : Bridge.smallChecks) {p : ℝ} (lo : 201/400 < p) (hi : p ≤ 107/200) :
    Quantum.ProjectiveOneBit p := by
  rcases le_total p (53/100) with h|h
  · exact inner small f m pr lo h
  · exact remainingSmall outer h hi

end Chart.Adaptive.Sector
end
end N18.Interpolation.LabelLaw.Ball
