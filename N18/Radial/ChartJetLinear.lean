import N18.Radial.ChartJets

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


variable (a b u : Point) (H K : Hessian) (r : ℝ)

theorem linear_add :
    linear (fun i => a i+b i) u = linear a u + linear b u := by
  simp only [linear,add_mul,sum_add_distrib]

theorem linear_scale :
    linear (fun i => r * a i) u = r * linear a u := by
  simp only [linear,mul_assoc,mul_sum]

theorem quadratic_add :
    quadratic (fun i j => H i j+K i j) u = quadratic H u + quadratic K u := by
  simp only [quadratic,add_mul,sum_add_distrib]

theorem quadratic_scale :
    quadratic (fun i j => r * H i j) u = r * quadratic H u := by
  simp only [quadratic,mul_assoc,mul_sum]

theorem quadratic_pair :
    quadratic (fun i j => a i * b j) u = linear a u * linear b u := by
  unfold quadratic linear
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

namespace Jet
variable {F G : Jet}

def add (F G : Jet) : Jet where
  val x := F.val x+G.val x
  grad x i := F.grad x i+G.grad x i
  hess x i j := F.hess x i j+G.hess x i j

def scale (r : ℝ) (F : Jet) : Jet where
  val x := r * F.val x
  grad x i := r * F.grad x i
  hess x i j := r * F.hess x i j

theorem Smooth.add (hf : F.Smooth) (hg : G.Smooth) : (F.add G).Smooth := by
  intro x hx y hy t ht
  obtain ⟨a,b⟩ := hf x hx y hy t ht
  obtain ⟨c,d⟩ := hg x hx y hy t ht
  simp only [Jet.add,linear_add,quadratic_add]
  exact ⟨a.add c,b.add d⟩

theorem Smooth.scale (hf : F.Smooth) (s : ℝ) : (F.scale s).Smooth := by
  intro x hx y hy t ht
  obtain ⟨a,b⟩ := hf x hx y hy t ht
  simp only [Jet.scale,linear_scale,quadratic_scale]
  exact ⟨a.const_mul s,b.const_mul s⟩

end Jet
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
