import N18.Radial.ChartCurvatureCompact

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

variable {Z : Type} [TopologicalSpace Z] {z : Z}

namespace Two

structure Regular (A : Z → Two) (z : Z) : Prop where
  f : ContinuousAt (fun t => (A t).f) z
  g : ContinuousAt (fun t => (A t).g) z
  k : ContinuousAt (fun t => (A t).k) z

namespace Regular
variable {A B : Z → Two}

theorem add (a : Regular A z) (b : Regular B z) : Regular (fun t => (A t).add (B t)) z :=
  ⟨a.f.add b.f,a.g.add b.g,a.k.add b.k⟩

theorem mul (a : Regular A z) (b : Regular B z) : Regular (fun t => (A t).mul (B t)) z :=
  ⟨a.f.mul b.f,(a.g.mul b.f).add (a.f.mul b.g),
    ((a.k.mul b.f).add ((continuousAt_const.mul a.g).mul b.g)).add (a.f.mul b.k)⟩

theorem poly (a : Regular A z) (p : P) : Regular (fun t => (A t).poly p) z := by
  have v (q : P) : ContinuousAt (fun t => val (A t).f q) z := (cont q).continuousAt.comp a.f
  exact ⟨v _,(v _).mul a.g,(((v _).mul a.g).mul a.g).add ((v _).mul a.k)⟩

theorem moving {x y v r : Z → ℝ} (a : ContinuousAt x z) (b : ContinuousAt y z)
    (u : ContinuousAt v z) (w : ContinuousAt r z) :
    Regular (fun t => Two.moving (x t) (y t) (v t) (r t)) z :=
  ⟨a,u.mul b,(w.mul b).sub ((u.mul u).mul a)⟩

end Regular
end Two

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
