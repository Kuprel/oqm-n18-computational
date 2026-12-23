import N18.Radial.ChartMidImage

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → V n}

structure Second (μ : Measure Ω) (f : Ω → V n) (G : Rect n n) : Prop where
  int : ∀ i j, Integrable (fun x => f x i * f x j) μ
  value : ∀ i j, (∫ x, f x i * f x j ∂μ) = G i j

namespace Second
variable {G : Rect n n} (g : Second μ f G)

include g

theorem symmetry (i j : Fin n) : G i j = G j i := by
  rw [← g.value,← g.value]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem dot_int (v : V n) : Integrable (fun x => inner (f x) v ^ 2) μ := by
  simp only [inner,sq,Finset.sum_mul,Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  refine ((g.int i j).mul_const (v i*v j)).congr (ae_of_all _ fun x => ?_)
  dsimp only
  ring

theorem dot_sq (v : V n) : (∫ x, inner (f x) v ^ 2 ∂μ) = cross G v v := by
  have e (x : Ω) : inner (f x) v ^ 2 = ∑ i, ∑ j, (f x i*f x j)*(v i*v j) := by
    simp only [inner,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (g.int i j).mul_const (v i*v j)))]
  simp only [cross,inner,act,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (g.int i j).mul_const (v i*v j))]
  simp only [integral_mul_const,g.value]
  exact Finset.sum_congr rfl fun j _ => by ring

end Second

end Moment
end
end N18.Interpolation.Shells
