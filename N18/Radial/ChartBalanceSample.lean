import N18.Radial.ChartBalanceLeast

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


structure Sample (α : Type) where
  x : α
  xx : α
  p : α
  z : α
  u : α
  q : α
  y : α
  v : α

namespace Sample
variable (C : Context) (m n : ℝ) (s : Sample ℝ)

def total (w z r : ℝ) :=
  combine C.d m n r (C.left.val z) (C.right.val z)
    (s.p+z*s.z+r*s.u) (s.q+z*s.y+r*s.v) - C.target +
    w * (r^2+z^2-2*s.x*z*r+s.xx-1)

def form (w : ℝ) : Form ℝ :=
  let a := (C.left.base:ℝ)-s.p
  let b := (C.left.slope:ℝ)-s.z
  let c := (C.right.base:ℝ)
  let f := (C.right.slope:ℝ)
  let l := 1-m
  let k := m-(C.d:ℝ)^2*n
  let g := (C.d:ℝ)*(m-n)
  let j := (C.d:ℝ)*n
  ⟨l*a+m*c-k*s.q-C.target+w*(s.xx-1),
    l*b+m*f-k*s.y,
    -(l*s.u+k*s.v)-g*(a+s.q)-j*c,
    -(g*(b+s.y)+j*f)-2*w*s.x,
    g*(s.u-s.v)+w,
    w⟩

theorem form_eq (w z r : ℝ) :
    (form C m n s w).val z r = total C m n s w z r := by
  unfold form Form.val total combine Line.val
  dsimp only
  ring

def atX (x : ℝ) : Sample ℝ :=
  let P := Three.ofData C.p C.s
  let Q := Three.ofData C.q C.s
  let f (p : Power.P) := sign C.b * Power.val x p
  ⟨x,x^2,f P.base,f P.lat,f P.axis,f Q.base,f Q.lat,f Q.axis⟩

theorem total_eq (a b x w z r : ℝ) :
    total C ((a+b)/2) (a*b) (atX C x) w z r =
      C.polar a b x z r - C.target + w * gram x z r := by
  have e (p : Ball.Data) :
      sign C.b*Power.val x (Three.ofData p C.s).base +
        z*(sign C.b*Power.val x (Three.ofData p C.s).lat) +
        r*(sign C.b*Power.val x (Three.ofData p C.s).axis) =
      response p C.s C.b x z r := by
    rw [response,Three.eval]
    ring
  simp only [total,atX,e,Context.polar,gram]

end Sample
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
