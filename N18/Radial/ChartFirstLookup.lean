import N18.Radial.ChartFirstSurface
import N18.Radial.ChartFirstSample
import N18.Radial.ChartFastShelfProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Fast Fast.Refine


theorem at_frozen (cost : ChargeAt) (R : Row) (y : Word) (g : Pair) (a : Bool) :
    (at4 (signedAt cost R.freeze (Edges.load R.sw.source) y) g).get a =
      let A := R.L.anchor y
      let M := snapshot A R.W a R.sw.d (R.p.get a) R.r
      let t := R.sw.source g.1
      cost A R.W g a ⟨M.value t A.z, M.bound t⟩ := by
  have e : (R.freeze.samples y).get =
      fun a => snapshot (R.L.anchor y) R.W a R.sw.d (R.p.get a) R.r :=
    funext (fun a => probe_eq R a y)
  simp only [signedAt,save4_ok,save2_ok,e,Edges.load]
  change cost _ _ _ _ ⟨_,Edges.bound _ _ (Edges.shelves _) _ (Edges.request _)⟩ = _
  erw [Edges.bound_eq]
  rfl

theorem from_row (F : Fixed.Series.Formula) (i : Fin 13) (δ : Pair → ℤ) (cost : ChargeAt)
    (L : Line) (W : Sizes) (y : Word) (g : Pair) (a : Bool) :
    (at4 (signedAt cost ((encodeSweep F i δ).row false L W).freeze
      (Edges.load (encodeSweep F i δ).source) y) g).get a =
      cost (L.anchor y) W g a (part F (L.anchor y) W g a) := by
  erw [at_frozen]
  simp only [Sweep.row,save2_ok,snapshot_ok,encodeSweep,memo2_eq]
  rfl

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
