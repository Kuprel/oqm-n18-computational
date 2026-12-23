import N18.Radial.ChartCurvatureAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

def lane (F : Table → ℝ) (a : Bool) (x : Frame × Bool) := F (x,a)

def requote (F : Table → ℝ) (x : Table) := split (lane F true) x + split (lane F false) x

theorem masked (E : Set Table) (F : Table → ℝ) (x : Table) :
    pick E true x * max (F x) 0 + pick E false x * max (-F x) 0 =
    Eᶜ.indicator (split (lane F x.2)) (x.1,true) +
      Eᶜ.indicator (split (lane F x.2)) (x.1,false) := by
  by_cases h : (x.1,true) ∈ Eᶜ <;> by_cases g : (x.1,false) ∈ Eᶜ <;>
    simp [pick,h,g,split,lane,sign,max_comm]

theorem amount_eq {E : Set Table} (hE : MeasurableSet E) {F : Table → ℝ}
    (hF : Integrable F tableLaw) :
    amount E F = ∫ x in Eᶜ, requote F x ∂tableLaw := by
  have ht (b : Bool) : Integrable (lane F b) (both uniform) := by
    cases b
    · exact (integrable_both.mp hF).2
    · exact (integrable_both.mp hF).1
  have hv (b : Bool) := (split_integrable (ht b)).indicator hE.compl
  have hu (b : Bool) : Integrable (fun x => Eᶜ.indicator (split (lane F b)) (x,true) +
      Eᶜ.indicator (split (lane F b)) (x,false)) (both uniform) :=
    (integrable_both.mp (hv b)).1.add (integrable_both.mp (hv b)).2
  unfold amount requote tableLaw
  simp_rw [masked]
  rw [integral_both,integral_add (hu true) (hu false),
    integral_add (split_integrable (ht true)).integrableOn (split_integrable (ht false)).integrableOn,
    ← integral_indicator hE.compl,← integral_indicator hE.compl,
    integral_both (hv true),integral_both (hv false)]
  exact integrable_both.mpr ⟨hu true,hu false⟩

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
