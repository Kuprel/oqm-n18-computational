import N18.Radial.ChartBalancePolar

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


namespace Context
variable (C : Context)

theorem polar_eq (a b y x z r : ℝ) :
    let f := fun u v => C.polar u v x z r
    f (blend y a b) (blend y a b) =
      blend y (blend y (f a a) (f a b)) (blend y (f a b) (f b b)) := by
  dsimp only
  unfold polar combine blend
  ring

theorem polar_lower (a b x z r : ℝ) (l : (C.target:ℝ) ≤ C.polar a a x z r)
    (m : (C.target:ℝ) ≤ C.polar a b x z r) (u : (C.target:ℝ) ≤ C.polar b b x z r)
    {k : ℝ} (hk : k ∈ Icc a b) : (C.target:ℝ) ≤ C.polar k k x z r := by
  obtain ⟨y,hy,e⟩ := Chart.Series.exists_blend hk
  have f := C.polar_eq a b y x z r
  dsimp only at f
  rw [← e,f]
  have h := Mesh.blend_mono hy (Mesh.blend_mono hy l m) (Mesh.blend_mono hy m u)
  rwa [Mesh.blend_repeat,Mesh.blend_repeat] at h

end Context
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
