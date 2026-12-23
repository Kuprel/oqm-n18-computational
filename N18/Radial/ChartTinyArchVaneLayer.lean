import N18.Radial.ChartTinyArchVaneEstimate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed
open Real

theorem panel_sum {T : Tilt} {B : Panel} {l u : ℚ} (h : l < u)
    {F : Table → ℝ} (J : ℝ → ℝ) (hJ : Continuous J) (hn : ∀ y, 0 ≤ J y)
    {H : ℝ} (hH : 0 ≤ H) (hc : ∀ x ∈ (panel T B l u).cut 1,
      F x ≤ H * J ((B.strip T).angle x.1.1)) {M : ℝ}
    (ht : ((∫ y in Icc B.sector.α B.sector.β, J y ∂unitLaw) / T.k) *
      ((u:ℝ)-l) ≤ M) :
    Major ((panel T B l u).cut 1) F (H * M) := by
  let I := ∫ y in Icc B.sector.α B.sector.β, J y ∂unitLaw
  refine Major.widen (weighted B.ring.C.straight B.ring.b (B.strip T)
    (l := l) (u := u) (P := 1) (Q := 0)
    (Rat.cast_le.mpr h.le) hH le_rfl
    hJ hn (M := I/T.k) le_rfl ?_) ?_
  · intro x hx
    have hp := hx.1.1
    refine ⟨x.1.1,⟨hp.2.1,hp.2.2⟩,B.sector.tag_eq _ hp,?_⟩
    simpa using hc x hx
  have h' : 0 ≤ (u:ℝ)-l := sub_nonneg.mpr (Rat.cast_le.mpr h.le)
  norm_num [gain,max_eq_left h']
  linarith only [mul_le_mul_of_nonneg_left ht hH]

end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
