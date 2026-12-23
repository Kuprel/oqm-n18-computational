import N18.Radial.ChartLatitudeMeridianTotal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

namespace LatitudeBand

def select (m n : Axis → ℚ) (i : Axis) := if 9 ≤ i.1.val then n i else m i

theorem split {T : Tilt} {u : ℚ} {p w m n : Axis → ℚ} {Q : Scenario}
    (h : Charges (active Q p w (window T u)) (fun i => (m i:ℝ)))
    (g : Charges (active Q p w (remaining T)) (fun i => (n i:ℝ))) :
    Charges (active Q p w (window T u ∪ remaining T))
      (fun i => (select m n i:ℝ)) := by
  intro i
  have sub : active Q p w (window T u ∪ remaining T) ⊆
      active Q p w (window T u) ∪ active Q p w (remaining T) := by
    intro x hx
    exact hx.1.imp (fun z => ⟨z,hx.2⟩) (fun z => ⟨z,hx.2⟩)
  by_cases e : 9 ≤ i.1.val
  · have z : Major (active Q p w (window T u)) (mark i) 0 :=
      Major.none (fun _ hx => le_of_eq (mark_secondary e hx.1.1))
    simpa only [select,if_pos e,zero_add] using (z.union (g i)).restrict sub
  have z : Major (active Q p w (remaining T)) (mark i) 0 :=
    Major.none (fun _ hx => le_of_eq (mark_none e hx.1.1))
  simpa only [select,if_neg e,add_zero] using ((h i).union z).restrict sub

theorem advance {u : ℚ} {p w m : Axis → ℚ} {Q : Scenario} {K : Bank.Rates}
    {A : Set Table} (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ u)
    (hp : ∀ i, Tiny.quote K (masses A) i ≤ (p i:ℝ))
    (hm : Charges (active Q p w (window Q.T u ∪ remaining Q.T)) (fun i => (m i:ℝ))) :
    ∀ i, masses A i ≤ (m i:ℝ) := by
  intro i
  refine (hm i).integral (mark_int i).integrableOn ?_
  filter_upwards [ae_restrict_mem ha.meas,ae_restrict_of_ae Mesh.almost,
    ae_restrict_of_ae (Arch.roots_null Q.T root)] with x hx hi hy
  refine ⟨?_,ha.restrictTo hp hx⟩
  by_cases e : primary x
  · rw [root_height] at hy
    exact Or.inl ⟨e,hi,lt_of_le_of_ne (Q.T.xi_range _).1 hy.symm,hu x hx hi e⟩
  exact Or.inr ⟨e,ho x hx,hi⟩

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
