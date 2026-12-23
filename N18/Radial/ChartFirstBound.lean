import N18.Radial.ChartFirstEnergy

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset N18.Interpolation.LabelLaw.Ball.Offers


variable {K R : Type} [Fintype K] [Fintype R] [LinearOrder R]
    {P : K × K → ℝ} {w s : K → ℝ} {δ : ℝ}
    (F : Factors Axis P w)

theorem row_cap (hs : ∀ j, 0 ≤ s j) (hu : ∀ j, s j ≤ 1)
    (hw : (∑ j, s j * w j) ≤ δ) (i : Axis) :
    row F.A (F.moments s) i ≤ F.limit δ i := by
  have e : row F.A (F.moments s) i = ∑ j, F.kernel.capped i j * s j := by
    simp only [row,Factors.moments,Factors.kernel,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  have t : F.limit δ i = F.kernel.ratio i * δ + ∑ j, F.kernel.offset i j := by
    simp only [Factors.limit,Factors.kernel,mul_add,sum_add_distrib,← mul_sum,add_assoc]
  rw [e,t]
  calc
    _ ≤ ∑ j, (F.kernel.ratio i * (s j * w j) + F.kernel.offset i j) := by
      refine sum_le_sum fun j _ => ?_
      have h := mul_le_mul_of_nonneg_right (F.kernel.major i j) (hs j)
      rw [add_mul,mul_assoc,mul_comm (w j)] at h
      exact h.trans (add_le_add le_rfl
        (mul_le_of_le_one_right (F.kernel.offset_pos i j) (hu j)))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hw (F.kernel.ratio_pos i)) le_rfl

theorem row_mono {U V : Rates} {X Y : Axis → ℝ}
    (hn : ∀ i j, 0 ≤ V i j) (hu : ∀ i j, U i j ≤ V i j)
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, X i ≤ Y i) (i : Axis) :
    row U X i ≤ row V Y i :=
  sum_le_sum fun j _ => mul_le_mul (hu i j) (hy j) (hx j) (hn i j)

variable {X D : R → Axis → ℝ} {z : Axis → ℝ}

omit [Fintype K] in
theorem row_prefix {U : Rates} (hU : ∀ i j, U i j ≤ F.A i j + F.B i j)
    (hx : ∀ k i, 0 ≤ X k i) (hd : ∀ k i, X k i ≤ D k i)
    (hz : ∀ i, row F.A (combine X) i ≤ z i)
    (b : Bool) (k : R) (i : Axis) :
    row U (Factors.running X b k) i ≤ F.query (Factors.running D b k) z i := by
  have hw (l : R) : wins b k l ∈ Icc (0:ℝ) 1 := by
    unfold wins
    split <;> norm_num
  have h (j : Axis) : 0 ≤ Factors.running X b k j :=
    sum_nonneg fun l _ => mul_nonneg (hx l j) (hw l).1
  have h' (j : Axis) : Factors.running X b k j ≤ Factors.running D b k j :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hd l j) (hw l).1
  have hc (j : Axis) : Factors.running X b k j ≤ combine X j :=
    sum_le_sum fun l _ => mul_le_of_le_one_right (hx l j) (hw l).2
  have e := row_mono (V:=fun i j => F.A i j + F.B i j)
    (fun i j => add_nonneg (F.hA i j) (F.hB i j)) hU h (fun j => le_rfl) i
  simp only [row,add_mul,sum_add_distrib] at e
  exact e.trans (add_le_add (le_min
    (row_mono F.hA (fun _ _ => le_rfl) h h' i)
    ((row_mono F.hA (fun _ _ => le_rfl) h hc i).trans (hz i)))
    (row_mono F.hB (fun _ _ => le_rfl) h h' i))

omit [Fintype K] in
theorem energy_le {U : Rates} (ht : ∀ i j, U i j = U j i)
    (hU : ∀ i j, U i j ≤ F.A i j + F.B i j)
    (hx : ∀ k i, 0 ≤ X k i) (hd : ∀ k i, X k i ≤ D k i)
    (hz : ∀ i, row F.A (combine X) i ≤ z i) {V : R → Axis → ℝ}
    (hv : ∀ k i, F.prices D z k i ≤ V k i) :
    applyRates U (combine X) (combine X) ≤ 2 * charge X V := by
  rw [price_identity U X ht]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hx k i)) (by norm_num)
  exact le_trans (div_le_div_of_nonneg_right
    (add_le_add (row_prefix F hU hx hd hz true k i) (row_prefix F hU hx hd hz false k i))
    (by norm_num)) (hv k i)

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
