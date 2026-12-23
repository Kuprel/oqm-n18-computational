import N18.Radial.ChartLatitudeRule
import N18.Radial.ChartFirstPays
import N18.Radial.ChartFirstAnisoNorth
import N18.Radial.ChartLatitudeTier
import N18.Radial.ChartFirstPriceRowsProof
import N18.Radial.ChartFirstFixedProof
import N18.Radial.ChartFirstPackedLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First First.Rules North Fast.Refine.Latitude


variable {n : ℕ}

theorem post_pays (v : Fast.PriceRows.Table (n+1)) : Pays (post v) := by
  intro B w m H y h hy
  simp only [post,dense_push]
  exact Step.push B m h ⟨h.pos.le,le_rfl⟩ hy

theorem score_ok {B : Book n} {R : Reserve} {M : Fast.Market}
    (h : score B R M = true) (s : ℕ) :
    B.verify R M 13500 (First.fits s 0 0 0) = true := by
  rw [Fast.Refine.Latitude.score,Bool.and_eq_true] at h
  rw [Book.verify,Bool.and_eq_true]
  refine ⟨h.1,?_⟩
  have e := of_decide_eq_true h.2
  simp only [Fast.PriceRows.debit_eq,Fast.PackedCost.cost_eq,FixedTilt.cost_eq,
    dense_cost,predict_cost] at e
  change (B.due _) = 0 at e
  simp [e,First.fits,Pay.resolution]

end Chart.Latitude
end
end N18.Interpolation.LabelLaw.Ball
