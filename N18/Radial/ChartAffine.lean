import N18.Radial.ChartGuard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


namespace Jet

def affine (i : Pair) (a b : ℝ) := (const a).add ((var i).scale (b-a))
def sub (F G : Jet) := F.add (G.scale (-1))
def div (F G : Jet) := F.mul G.inv

theorem affine_ok (i : Pair) (a b : ℝ) : (affine i a b).Smooth :=
  (const_ok _).add ((var_ok _).scale _)

theorem affine_val (i : Pair) (a b : ℝ) (z : Point) :
    (affine i a b).val z = blend (z i) a b := by
  simp only [affine,add,const,scale,var,blend]
  ring

theorem affine_grad (i : Pair) (a b : ℝ) (z : Point) (j : Pair) :
    (affine i a b).grad z j = if j=i then b-a else 0 := by
  simp [affine,add,const,scale,var,mul_ite]

theorem affine_hess (i : Pair) (a b : ℝ) (z : Point) (j k : Pair) :
    (affine i a b).hess z j k = 0 := by
  simp [affine,add,const,scale,var]

variable {F G : Jet}

theorem Smooth.sub (hf : F.Smooth) (hg : G.Smooth) : (F.sub G).Smooth :=
  hf.add (hg.scale _)

theorem Smooth.div (hf : F.Smooth) (hg : G.Smooth)
    (hn : ∀ x ∈ cube Pair, G.val x ≠ 0) : (F.div G).Smooth :=
  hf.mul (hg.inv hn)

theorem sub_val (F G : Jet) (z : Point) : (F.sub G).val z = F.val z-G.val z := by
  simp [sub,add,scale,sub_eq_add_neg]

theorem div_val (F G : Jet) (z : Point) : (F.div G).val z = F.val z/G.val z :=
  (div_eq_mul_inv _ _).symm

end Jet
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
