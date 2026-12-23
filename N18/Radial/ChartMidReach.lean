import N18.Radial.ChartMidPriceScale

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Limit

variable {k : ℕ} (T : Block 8 (k+1)) (A : Affine)

theorem center_eq (i : Fin 8) : (Affine.ofRows T).center.get i = T i 0 := by
  simp [Affine.ofRows]

theorem dot_eq (i j : Fin 8) :
    ((Affine.ofRows T).dot i j:ℝ) = ∑ u : Fin k, (T i u.succ:ℝ) * T j u.succ := by
  simp [Affine.dot,Affine.ofRows,sumI_eq]

theorem reach (i : Fin 8) :
    Ranged (shellReal T i) (price ((Affine.ofRows T).reach i)) := by
  have q := rootUp_bound ((Affine.ofRows T).dot i i)
  rw [dot_eq] at q
  have e : 0 ≤ price (rootUp ((Affine.ofRows T).dot i i)) :=
    div_nonneg (rootUp_pos _) price_pos.le
  unfold Ranged
  simp only [Affine.reach,price_add,price_mag,center_eq,shellReal,add_sub_cancel_left]
  refine ⟨le_add_of_nonneg_right e,?_⟩
  simp only [normSq,tail,shellReal,price,sq,div_mul_div_comm,← Finset.sum_div] 
  exact div_le_div_of_nonneg_right (by simpa only [sq] using q) (mul_nonneg price_pos.le price_pos.le)

def total := sumI A.reach

def weighted (i : Fin 2) :=
  sumI (fun j : Fin 4 => A.reach (index8 (i,j)) * (frequency j:ℤ)^2)

def trend := max (weighted A 0) (weighted A 1)

theorem rows : RowBounds (shellReal T) (price (total (Affine.ofRows T)))
    (price (trend (Affine.ofRows T))) := by
  refine ⟨fun i => price ((Affine.ofRows T).reach i),reach T,?_,?_⟩
  · exact (price_sum _).ge
  intro i
  have m : weighted (Affine.ofRows T) i ≤ trend (Affine.ofRows T) := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply le_trans _ (price_mono m)
  rw [weighted,price_sum]
  simp only [price_mul,Int.cast_pow,Int.cast_natCast,le_refl]

end Limit

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
