import N18.Radial.ChartHatSum
import N18.Radial.ChartMomentCover
import N18.Radial.ChartMomentRadius

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


/-- The four Fourier coefficients of a block of the folded kernel. -/
def harmonic (a : Coeff) : Fin 4 → ℚ :=
  ![(a.same+a.diff)/2 + a.linear + 3*a.square/2,
    (a.same-a.diff)/2, -(a.linear+2*a.square), a.square/2]

def level (j : Fin 3) : ℝ := j.val - (1:ℝ)
def fourth (j : Fin 3) : ℝ := if j.val = 1 then -3 else 1

def projection (s : Slot) : Fin 4 → ℝ :=
  ![1, if s.1 then 1 else -1, level s.2, fourth s.2]

theorem expand_linear (i j : Fin 3) :
    linearSlot i j = 1 - level i * level j := by
  unfold linearSlot level
  ring

theorem expand_square (i j : Fin 3) :
    squareSlot i j = 3/2 - 2*level i*level j + fourth i*fourth j/2 := by
  fin_cases i <;> fin_cases j <;> norm_num [squareSlot,level,fourth]

theorem expand_eval (x : Coeff) (i j : Slot) :
    x.eval i j = ∑ h, projection i h * (harmonic x h:ℝ) * projection j h := by
  rw [Coeff.eval,expand_linear,expand_square]
  cases hs : i.1 <;> cases ht : j.1 <;>
    simp [Fin.sum_univ_succ,projection,harmonic,hs,ht] <;> ring

def block (r : ℝ) (ps : List Patch) (i j : Fin 22) (h : Fin 4) :=
  blend r (harmonic (packed true lowPairs i j) h) (harmonic (packed false ps i j) h)

theorem expand_both (ps : List Patch) (r : ℝ) (i j : Axis) :
    Bank.both r ps i j = ∑ h, projection i.2 h * block r ps i.1 j.1 h * projection j.2 h := by
  rw [both_packed,expand_eval,expand_eval]
  simp only [blend,block,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

abbrev index88 : Fin 22 × Fin 4 ≃ Fin 88 := finProdFinEquiv

theorem expand88 (f : Fin 88 → ℝ) :
    (∑ i, f i) = ∑ j : Fin 22, ∑ k : Fin 4, f (index88 (j,k)) :=
  (Equiv.sum_comp index88 f).symm.trans (Fintype.sum_prod_type _)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
