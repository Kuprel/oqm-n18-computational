import N18.Radial.ChartPanels

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset

abbrev Hessian := Pair → Pair → ℝ

structure Jet where
  val : Point → ℝ
  grad : Point → Point
  hess : Point → Hessian

def quadratic (H : Hessian) (u : Point) : ℝ :=
  ∑ i, ∑ j, H i j * u i * u j

def linear (a u : Point) : ℝ := ∑ i, a i * u i

namespace Jet

def Smooth (F : Jet) : Prop :=
  ∀ x ∈ cube Pair, ∀ y ∈ cube Pair, ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => F.val (line x y s)) (linear (F.grad (line x y t)) (y-x)) t ∧
    HasDerivAt (fun s => linear (F.grad (line x y s)) (y-x))
      (quadratic (F.hess (line x y t)) (y-x)) t

def const (c : ℝ) : Jet where
  val _ := c
  grad _ _ := 0
  hess _ _ _ := 0

def var (i : Pair) : Jet where
  val z := z i
  grad _ j := if j=i then 1 else 0
  hess _ _ _ := 0

theorem const_ok (c : ℝ) : (const c).Smooth := by
  intro x hx y hy t ht
  simp only [const,linear,quadratic,zero_mul,sum_const_zero]
  exact ⟨hasDerivAt_const t c,hasDerivAt_const t 0⟩

theorem var_ok (i : Pair) : (var i).Smooth := by
  intro x hx y hy t ht
  simp only [var,linear,quadratic,zero_mul,sum_const_zero,ite_mul,one_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  refine ⟨?_,hasDerivAt_const t _⟩
  simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have p := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const (x i)).add
    ((hasDerivAt_id' t).mul_const (y i))
  rw [show y i-x i = (0-1)*x i + 1*y i by ring]
  exact p

end Jet
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
