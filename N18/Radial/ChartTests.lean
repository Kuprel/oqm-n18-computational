import N18.Radial.ChartSwitch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Records Series Threshold N18.Interpolation.LabelLaw.Ball.Offers

def high := makeProfile high_transforms high_fields
def wide := makeProfile outer_transforms outer_fields

structure InnerTests : Prop where
  first : Margins innerFirst high (3/50) highPairs (27/2000) (9/200)
  second : Tops innerLow high (3/50) highPairs (9/200) (17/200)
  third : Tops innerMid high (3/50) highPairs (17/200) (3/20)
  middle : Middle.Data Middle.InnerGrid high (3/50) highPairs
  last : Bottoms innerLast high (3/50) highPairs (1/10)

structure OuterTests : Prop where
  first : Margins outerFirst wide (7/100) outerPairs (27/2000) (9/200)
  second : Tops outerLow wide (7/100) outerPairs (9/200) (3/20)
  middle : Middle.Data Middle.OuterGrid wide (7/100) outerPairs
  last : Bottoms outerLast wide (7/100) outerPairs (1/10)

theorem InnerTests.valid (h : InnerTests) : Offers.largerChecks := by
  intro p t hp hq ht
  have hc : bias p ∈ Icc (0:ℝ) (3/50) := by
    unfold bias
    constructor <;> linarith
  have hc' : bias p ∈ Icc (Mesh.rad 0) (Mesh.rad 60000) := by
    norm_num [Mesh.rad]
    exact hc
  have M : Model highPairs (bias p/(3/50)) (required hp hq (tilt t ht))
      (surface high (3/50) (bias p) t) := inner_model hp hq ht
  constructor <;> intro E hr hs <;> apply Offers.paid_of_meets hr
  · exact h.first.holds innerFirst_valid ht hc' M hs
  · rcases le_total (NorthSize.q E) (17/200) with e|e
    · exact h.second.holds innerLow_valid ht hc' M ⟨hs.1,e⟩
    · exact h.third.holds innerMid_valid ht hc' M ⟨e,hs.2⟩
  · exact h.middle.holds ht M (fun k => Middle.InnerGrid.bound ht k hc) hs
  · exact h.last.holds innerLast_valid ht hc' M (by linarith only [hs.1])

theorem OuterTests.valid (h : OuterTests) : Bridge.largerChecks := by
  intro p t lo hp hq ht
  have hc : bias p ∈ Icc (3/50:ℝ) (7/100) := by
    unfold bias
    constructor <;> linarith
  have hc' : bias p ∈ Icc (Mesh.rad 60000) (Mesh.rad 70000) := by
    norm_num [Mesh.rad]
    exact hc
  have M : Model outerPairs (bias p/(7/100)) (Bridge.needed hp hq (tilt t ht))
      (surface wide (7/100) (bias p) t) := outer_model hp hq ht
  constructor <;> intro E hr hs <;> apply Bridge.paid_of_meets hr
  · exact h.first.holds outerFirst_valid ht hc' M hs
  · exact h.second.holds outerLow_valid ht hc' M hs
  · exact h.middle.holds ht M (fun k => Middle.OuterGrid.bound ht k hc) hs
  · exact h.last.holds outerLast_valid ht hc' M (by linarith only [hs.1])

theorem by_series (n : Offers.byCells) (g : InnerTests) (m : Bridge.smallChecks) (k : OuterTests)
    {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) : Quantum.ProjectiveOneBit p :=
  below535_of_cells n g.valid m k.valid hp hq

end Chart
end
end N18.Interpolation.LabelLaw.Ball
