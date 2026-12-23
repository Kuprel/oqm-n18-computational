import N18.Radial.ChartMidRules

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule
variable {n : ℕ} {J : Rule n} {f : ℝ → ℝ → ℝ} {u v : ℝ}

/-- Tolerance and scale check for a tensor quadrature of degree 161. -/
def Ready (J : Rule n) (u v : ℝ) :=
  J.Valid ∧ ∃ H : ℚ, H ≤ 6 ∧ 161*u ≤ H ∧ 161*v ≤ H ∧ J.tolerance H ≤ fineBound

theorem tensor_161 (hJ : J.Ready u v) (hu : 0 < u) (hv : 0 < v)
    (hc : Continuous f.uncurry) (hf : ∀ t, Spectrum 161 (f t))
    (hg : ∀ t, Spectrum 161 (fun x => f x t)) (hb : ∀ x y, |f x y| ≤ 2500) (a b : ℝ) :
    |mean (fun x => mean (f x) b v) a u - J.grid f a b u v| ≤ 162/1000000000000 := by
  obtain ⟨p,H,hH,x,y,w⟩ := hJ
  refine (tensor_error p hu hv (by simpa using x : ((161:ℕ):ℝ)*u ≤ H)
    (by simpa using y) hH hc hf hg hb a b).trans ?_
  have h : (J.tolerance H:ℝ) ≤ fineBound := by exact_mod_cast w
  norm_num [fineBound] at h ⊢
  linarith only [h]

theorem ready7 (hu : u ≤ 1/32) (hv : v ≤ 1/32) : rule7.Ready u v := by
  obtain ⟨p,w⟩ := rules_ok.1
  refine ⟨p,161/32,by norm_num,?_,?_,w⟩ <;> push_cast <;> linarith only [hu,hv]

theorem ready5 (hu : u ≤ 1/64) (hv : v ≤ 1/64) : rule5.Ready u v := by
  obtain ⟨p,w⟩ := rules_ok.2.1
  refine ⟨p,161/64,by norm_num,?_,?_,w⟩ <;> push_cast <;> linarith only [hu,hv]

theorem ready4 (hu : u ≤ 1/128) (hv : v ≤ 1/128) : rule4.Ready u v := by
  obtain ⟨p,w⟩ := rules_ok.2.2.1
  refine ⟨p,161/128,by norm_num,?_,?_,w⟩ <;> push_cast <;> linarith only [hu,hv]

theorem ready3 (hu : u ≤ 1/512) (hv : v ≤ 1/512) : rule3.Ready u v := by
  obtain ⟨p,w⟩ := rules_ok.2.2.2.1
  refine ⟨p,161/512,by norm_num,?_,?_,w⟩ <;> push_cast <;> linarith only [hu,hv]

theorem ready2 (hu : u ≤ 1/4096) (hv : v ≤ 1/4096) : rule2.Ready u v := by
  obtain ⟨p,w⟩ := rules_ok.2.2.2.2
  refine ⟨p,161/4096,by norm_num,?_,?_,w⟩ <;> push_cast <;> linarith only [hu,hv]

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
