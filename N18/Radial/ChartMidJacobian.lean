import N18.Radial.ChartMidWaves

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Strip
open Real Rule

variable (L : Strip) (w : Site) (k : Choice)

/-- Second moments in a latitude-longitude rectangle, including
the latitude Jacobian of the folded uniform law. -/
def integrand (i j : Fin 9) (x y : ℝ) :=
  L.localVec w k x y i * L.localVec w k x y j * cos x

theorem integrand_spec (i j : Fin 9) : BiSpec 161 (L.integrand w k i j) :=
  ((L.local_spec w k i).mul (L.local_spec w k j)).mul BiSpec.cos_x

variable {w}
theorem integrand_bound (h : w.Valid) (i j : Fin 9) (x y : ℝ) :
    |L.integrand w k i j x y| ≤ 2500 := by
  rw [integrand,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (L.local_bound k h x y i) (L.local_bound k h x y j)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

variable {n : ℕ} {J : Rule n} {u v : ℝ}

theorem integrand_error (h : w.Valid) (i j : Fin 9) (a b : ℝ)
    (hJ : J.Ready u v) (hu : 0 < u) (hv : 0 < v) :
    |mean (fun x => mean (L.integrand w k i j x) b v) a u -
      J.grid (L.integrand w k i j) a b u v| ≤ 162/1000000000000 := by
  have t := L.integrand_spec w k i j
  exact tensor_161 hJ hu hv t.cont t.lon t.lat (L.integrand_bound k h i j) _ _

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
