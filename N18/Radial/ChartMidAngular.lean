import N18.Radial.ChartMidProjection
import N18.Radial.ChartLocation
import N18.Radial.MeshChord

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh

def bend (p : V 8) (i : Fin 2) :=
  ∑ j : Fin 4, |p (index8 (i,j))| * (frequency j:ℝ)^2

def rowSum (s : ℝ) (p : V 8) (i : Fin 2) (x : ℝ) :=
  ∑ j : Fin 4, s * p (index8 (i,j)) * tone j x

def interp (s : ℝ) (p : V 8) (z x : ℝ) :=
  blend z (rowSum s p 0 x) (rowSum s p 1 x)

variable {s a b u M : ℝ}

theorem row_chord (p : V 8) (i : Fin 2) (hs : |s| = 1)
    (ht : u ∈ Icc (0:ℝ) 1) (h : a ≤ b) (hm : bend p i ≤ M) :
    rowSum s p i (blend u a b) ≤
      blend u (rowSum s p i a) (rowSum s p i b) + M*(b-a)^2/8 := by
  refine le_trans ?_ (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (by norm_num)))
  rw [rowSum,rowSum,rowSum,← sum_blend,bend,Finset.sum_mul,Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have t := mul_le_mul_of_nonneg_left (wave_error h ht (frequency j))
    (abs_nonneg (s*p (index8 (i,j))))
  have e := (le_abs_self (s*p (index8 (i,j))*waveError a b u (frequency j))).trans
    ((abs_mul _ _).le.trans t)
  rw [abs_mul,hs,one_mul] at e
  unfold waveError blend at e
  unfold tone blend
  linarith only [e]

theorem interp_chord {p : V 8} (hs : |s| = 1)
    (ht : u ∈ Icc (0:ℝ) 1) (h : a ≤ b) (hm : ∀ i, bend p i ≤ M)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    interp s p z (blend u a b) ≤
      blend u (interp s p z a) (interp s p z b) + M*(b-a)^2/8 := by
  refine (blend_mono hz (row_chord p 0 hs ht h (hm 0))
    (row_chord p 1 hs ht h (hm 1))).trans_eq ?_
  unfold interp blend
  ring

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
