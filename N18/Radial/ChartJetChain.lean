import N18.Radial.ChartJetLinear

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


namespace Jet
variable {F G : Jet}

def mul (F G : Jet) : Jet where
  val x := F.val x * G.val x
  grad x i := G.val x * F.grad x i + F.val x * G.grad x i
  hess x i j := (G.grad x i * F.grad x j + G.val x * F.hess x i j) +
    (F.grad x i * G.grad x j + F.val x * G.hess x i j)

theorem Smooth.mul (hf : F.Smooth) (hg : G.Smooth) : (F.mul G).Smooth := by
  intro x hx y hy t ht
  obtain ⟨a,b⟩ := hf x hx y hy t ht
  obtain ⟨c,d⟩ := hg x hx y hy t ht
  simp only [Jet.mul,linear_add,linear_scale,quadratic_add,quadratic_scale,quadratic_pair]
  constructor
  · rw [mul_comm (G.val _)]; exact a.mul c
  · exact (c.mul b).add (a.mul d)

def comp (F : Jet) (f g h : ℝ → ℝ) : Jet where
  val x := f (F.val x)
  grad x i := g (F.val x) * F.grad x i
  hess x i j := h (F.val x) * (F.grad x i * F.grad x j) + g (F.val x) * F.hess x i j

theorem Smooth.comp (hf : F.Smooth) {f g h : ℝ → ℝ}
    (h1 : ∀ x ∈ cube Pair, HasDerivAt f (g (F.val x)) (F.val x))
    (h2 : ∀ x ∈ cube Pair, HasDerivAt g (h (F.val x)) (F.val x)) :
    (F.comp f g h).Smooth := by
  intro x hx y hy t ht
  obtain ⟨a,b⟩ := hf x hx y hy t ht
  have c := in_cube hx hy ht
  simp only [Jet.comp,linear_scale,quadratic_add,quadratic_scale,quadratic_pair]
  refine ⟨(h1 _ c).comp t a,?_⟩
  rw [← mul_assoc (h _)]
  exact ((h2 _ c).comp t a).mul b

end Jet
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
