import N18.Radial.ChartMidSignedRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

def shapeAt (z : ℝ) (i : Fin 2) := if i = 0 then 1-z else z

def corner (z y : ℝ) : V 8 :=
  fun j => shapeAt z (index8.symm j).1 * tone (index8.symm j).2 y

theorem interp_eq (s : ℝ) (p : V 8) (z y : ℝ) :
    interp s p z y = s * Shells.inner (corner z y) p := by
  rw [Shells.inner,expand8,Fin.sum_univ_two,interp,rowSum,rowSum,blend]
  simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib,corner,Equiv.symm_apply_apply,
    shapeAt,one_ne_zero,if_false,if_true]
  refine sum_congr rfl fun _ _ => ?_
  ring

variable {k : ℕ} {u : V k} {a : V (k+1)} {s C δ N z y : ℝ} {B : Rect 8 (k+1)}

def Cone (s : ℝ) (a : V (k+1)) (C : ℝ) :=
  s*a 0 ≤ C ∧ normSq (tail a) ≤ (C-s*a 0)^2

theorem Cone.eval (h : Cone s a C) (hs : |s| = 1) (hu : normSq u ≤ 1) :
    s * Shells.inner a (head 1 u) ≤ C := by
  rw [head_dot,mul_one,mul_add]
  refine add_le_of_le_sub_left ((le_abs_self _).trans ?_)
  rw [abs_mul,hs,one_mul]
  exact (dot_abs hu _).trans ((Real.sqrt_le_iff).mpr ⟨sub_nonneg.mpr h.1,h.2⟩)

def Tested (B : Rect 8 (k+1)) (s δ C z y : ℝ) :=
  ∃ v : V 8, (∀ i, |corner z y i - v i| ≤ δ) ∧ Cone s (pull B v) C

theorem Tested.eval (h : Tested B s δ C z y) (hs : |s| = 1) (hδ : 0 ≤ δ)
    (hu : normSq u ≤ 1) (hl : l1 (act B (head 1 u)) ≤ N) :
    interp s (act B (head 1 u)) z y ≤ C + δ*N := by
  obtain ⟨v,e,h⟩ := h
  let p := act B (head 1 u)
  have f : s * Shells.inner v p ≤ C := by
    unfold p
    rw [commute,inner_comm]
    exact h.eval hs hu
  have g : |Shells.inner p (corner z y - v)| ≤ δ*N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((le_trans ?_
      (mul_le_mul_of_nonneg_left hl hδ)))
    rw [l1,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,Pi.sub_apply,mul_comm]
    exact mul_le_mul_of_nonneg_right (e i) (abs_nonneg _)
  rw [interp_eq]
  have d := le_abs_self (s * Shells.inner p (corner z y - v))
  rw [abs_mul,hs,one_mul] at d
  have m := d.trans g
  rw [dot_sub,inner_comm p,inner_comm p] at m
  change s * Shells.inner (corner z y) p ≤ _
  linarith only [m,f]

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
