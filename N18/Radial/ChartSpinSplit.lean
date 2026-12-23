import N18.Radial.ChartTrack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


theorem Jet.affine_motion (i : Pair) (a b : ℝ) (z v w : Point) :
    linear ((Jet.affine i a b).grad z) (w-v) =
      (Jet.affine i a b).val w - (Jet.affine i a b).val v := by
  simp only [linear,affine_grad,affine_val,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,Pi.sub_apply,blend]
  ring

namespace Zone
variable (D : Zone) (a : Bool)

def coeffC (z : Point) := sign a*D.R.val z/(D.root.val z*(D.denom a).val z)
def coeffT (z : Point) := D.root.val z/(D.denom a).val z

theorem speed_split (z : Point) (i : Pair) :
    D.speed a z i = D.coeffC a z*D.c.grad z i+D.coeffT a z*D.θ.grad z i := by
  rw [speed,coeffC,coeffT]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem linear_speed (z v w : Point) :
    linear (D.speed a z) (w-v) = D.coeffC a z*(D.c.val w-D.c.val v) +
      D.coeffT a z*(D.θ.val w-D.θ.val v) := by
  rw [show D.speed a z = _ from funext (D.speed_split a z),linear_add,linear_scale,
    linear_scale,c,θ,Jet.affine_motion,Jet.affine_motion]

def Narrow := ∀ z ∈ cube Pair, |D.c.val z| ≤ 7/100

theorem narrow (h : D.u.bias.1 ≤ 70000 ∧ D.u.bias.2 ≤ 70000) : D.Narrow := by
  intro z hz
  have h0 : 0 ≤ rad D.u.bias.1 := by unfold rad; positivity
  have h1 : 0 ≤ rad D.u.bias.2 := by unfold rad; positivity
  have hx : z (false,false) ∈ Icc (0:ℝ) 1 := ⟨hz.1 _,hz.2 _⟩
  have e (n : ℕ) (hn : n ≤ 70000) : rad n ≤ 7/100 := by
    have u : (n:ℝ) ≤ 70000 := by exact_mod_cast hn
    unfold rad
    linarith only [u]
  have b := blend_mono hx (e _ h.1) (e _ h.2)
  rw [blend_repeat] at b
  rw [c_eq,Series.Cell.C,abs_of_nonneg (blend_nonneg hx.1 hx.2 h0 h1)]
  exact b

theorem Narrow.good {D : Zone} (h : D.Narrow) : D.Good :=
  fun z hz => (h z hz).trans_lt (by norm_num)

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
