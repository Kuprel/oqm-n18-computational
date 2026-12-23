import N18.Radial.ChartMidUnity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Strip
open Mesh Real

variable (L : Strip) (k : Choice) {w : Site} {P : Pane} {n : ℕ} {J : Rule n}
    {A ε : ℝ} {G : Rect 9 9}

/-- Exact area-weighted second moment on a rectangular patch. -/
theorem pair_integral (w : Site) (h : P.Good) (i j : Fin 9) :
    (∫ R in P.region, L.observe k w R i * L.observe k w R j ∂uniform) =
      P.area * P.expectation (L.integrand w k i j) := by
  have hc := ((L.local_spec w k i).mul (L.local_spec w k j)).cont
  exact h.volume hc

def gridGram (w : Site) (P : Pane) (J : Rule n) : Rect 9 9 := fun i j =>
  J.grid (L.integrand w k i j) P.x P.y P.u P.v

theorem verify (hw : w.Valid) (h : P.Good) (hj : J.Ready P.u P.v)
    (ha : 0 < A) (he : 0 ≤ ε)
    (hm : ∀ i j, |P.area * L.gridGram k w P J i j - A*G i j| +
      P.area * (162/1000000000000) ≤ A*ε) :
    Moment.Local (uniform.restrict P.region) (L.observe k w) G unity A ε := by
  refine ⟨fun i => (L.observe_int k hw i).integrableOn,
    fun i j => (L.pair_int k hw i j).integrableOn,ha,he,?_,
    ae_of_all _ (L.observe_unity k w),unity_size.le⟩
  intro i j
  rw [L.pair_integral k w h]
  have ht := L.integrand_error k hw i j P.x P.y hj h.u h.v
  refine (abs_sub_le _ (P.area * L.gridGram k w P J i j) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos h.area,add_comm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht h.area.le)).trans (hm i j)

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
