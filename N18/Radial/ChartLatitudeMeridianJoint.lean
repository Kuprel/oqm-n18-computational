import N18.Radial.ChartLatitudeMeridianFrontCharges
import N18.Radial.ChartLatitudeMeridianRoute
import N18.Radial.ChartMidMeridianAsideValid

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

variable {Q : Scenario} {K : Bank.Rates} {A : Set Table}
  {u : ℚ} {w : Axis → ℚ} {m : TinyNative.Index ℚ}

theorem primary_bound
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ u)
    (h : Charges (Main.area Q w u (Tiny.quote K (masses A))) (fun i => (m.get i:ℝ)))
    (i : Axis) (e : ¬ 9 ≤ i.1.val) : masses A i ≤ (m.get i:ℝ) := by
  have z : Major (remaining Q.T) (mark i) 0 :=
    Major.none (fun _ hx => le_of_eq (mark_none e hx.1))
  rw [← add_zero (↑(m.get i) : ℝ)]
  refine ((h i).union z).integral (mark_int i).integrableOn ?_
  filter_upwards [ae_restrict_mem ha.meas,ae_restrict_of_ae Mesh.almost,
    ae_restrict_of_ae (Arch.roots_null Q.T root)] with x hx hi hy
  by_cases a : primary x
  · rw [root_height] at hy
    exact Or.inl ⟨⟨a,hi,lt_of_le_of_ne (Q.T.xi_range _).1 hy.symm,hu x hx hi a⟩,ha.active x hx⟩
  exact Or.inr ⟨a,ho x hx,hi⟩

theorem partner_bound
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (h : Charges (sublevel (remaining Q.T) (Q.residual (fun i => (w i:ℝ)))
      (Tiny.quote K (masses A))) (fun i => (m.get i:ℝ)))
    (i : Axis) (e : 9 ≤ i.1.val) : masses A i ≤ (m.get i:ℝ) := by
  have z : Major {x | primary x} (mark i) 0 :=
    Major.none (fun _ hx => le_of_eq (mark_secondary e hx))
  rw [← add_zero (↑(m.get i) : ℝ)]
  refine ((h i).union z).integral (mark_int i).integrableOn ?_
  filter_upwards [ae_restrict_mem ha.meas,ae_restrict_of_ae Mesh.almost] with x hx hi
  by_cases a : primary x
  · exact Or.inr a
  exact Or.inl ⟨⟨a,ho x hx,hi⟩,ha.active x hx⟩

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
