import N18.Radial.ChartCurvatureChannel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Box.Poly

structure Two where
  f : ℝ
  g : ℝ
  k : ℝ

namespace Two

def At (J : ℝ → Two) (x : ℝ) :=
  HasDerivAt (fun y => (J y).f) (J x).g x ∧ HasDerivAt (fun y => (J y).g) (J x).k x

def mul (a b : Two) : Two := ⟨a.f*b.f, a.g*b.f+a.f*b.g, a.k*b.f+2*a.g*b.g+a.f*b.k⟩

def add (a b : Two) : Two := ⟨a.f+b.f,a.g+b.g,a.k+b.k⟩

def poly (a : Two) (p : P) : Two :=
  ⟨val a.f p,val a.f (diff p)*a.g,val a.f (diff (diff p))*a.g*a.g+val a.f (diff p)*a.k⟩

variable {A B : ℝ → Two} {x : ℝ}

theorem At.const (z : ℝ) : At (fun _ => ⟨z,0,0⟩) x :=
  ⟨hasDerivAt_const x z,hasDerivAt_const x 0⟩

theorem At.mul (ha : At A x) (hb : At B x) :
    At (fun y => (A y).mul (B y)) x := by
  refine ⟨ha.1.mul hb.1,?_⟩
  change HasDerivAt (fun y => (A y).g*(B y).f+(A y).f*(B y).g)
    ((A x).k*(B x).f+2*(A x).g*(B x).g+(A x).f*(B x).k) x
  convert (ha.2.mul hb.1).add (ha.1.mul hb.2) using 1 <;> first | rfl | ring

theorem At.add (ha : At A x) (hb : At B x) :
    At (fun y => (A y).add (B y)) x :=
  ⟨ha.1.add hb.1,ha.2.add hb.2⟩

theorem At.poly (ha : At A x) (p : P) : At (fun y => (A y).poly p) x :=
  ⟨(Box.Poly.slope p _).comp x ha.1, ((Box.Poly.slope (diff p) _).comp x ha.1).mul ha.2⟩

def pack (a : Two) (v r : ℝ) : Fin 3 → ℝ := ![a.k, 2*a.g*v+a.f*r, a.f*v*v]

def moving (x y v r : ℝ) : Two := ⟨x,v*y,r*y-v*v*x⟩

theorem pack_eq (a : Two) (p : P) (x y v r : ℝ) :
    (a.mul ((moving x y v r).poly p)).k = curvature p (a.pack v r) x y := by
  simp [mul,poly,curvature,pack,moving]
  ring

end Two

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
