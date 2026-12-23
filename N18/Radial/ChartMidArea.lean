import N18.Radial.ChartMidBeam

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

def measureWord (z : ℤ) := z*unit/Fixed.Circle.pi57

theorem measure_near {z : ℤ} {A : ℝ}
    (h : Near z (A*π) 2) (ha : |A| ≤ 1) : Near (measureWord z) A 2 := by
  let D := Fixed.Circle.pi57
  have r : (3:ℝ) ≤ real D := by norm_num [D,real,Fixed.Circle.pi57,unit]
  have r₀ : 0 < real D := by linarith only [r]
  have e : |real D - π| ≤ tick := by
    simpa only [Near,one_mul] using capture_near Fixed.Circle.pi_ok
  have p : |A*π-A*real D| ≤ tick := by
    rw [← mul_sub,abs_mul,abs_sub_comm π]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans e
  have f := (abs_sub_le (real z) (A*π) (A*real D)).trans (add_le_add h p)
  have g := MidCalc.ratio z (show 0 < D by decide)
  have m : (z:ℝ)/D = real z / real D := by
    unfold real
    have := unit_cast
    rw [div_div_div_cancel_right₀ this.ne']
  rw [m] at g
  refine (g.link (l:=1) ?_).mono (by norm_num)
  rw [div_sub' r₀.ne',abs_div,abs_of_pos r₀,div_le_iff₀ r₀]
  rw [mul_comm (real D) A]
  linarith only [f,mul_le_mul_of_nonneg_left r tick_pos.le]

def Edges.areaI (E : Edges) :=
  measureWord (product (E.b-E.a) (E.d-E.c))

theorem Edges.area_near {E : Edges} {P : Pane} (p : P.Good) (h : E.Matches P 2)
    (f : E.fits 16) : Near E.areaI P.area 2 := by
  obtain ⟨a,b⟩ := fits_ok (h.mono (by norm_num)) (by decide) f
  norm_num [Pane.u,Pane.v] at a b
  have x : |P.b-P.a| ≤ 1/16 := by rw [abs_of_pos (sub_pos.mpr p.rise)]; linarith only [a]
  have y : |P.d-P.c| ≤ 1/16 := by rw [abs_of_pos (sub_pos.mpr p.run)]; linarith only [b]
  have u := h.2.1.sub h.1
  have v := h.2.2.2.sub h.2.2.1
  have z := u.mul v x (v.bound y (N:=1/8) (by norm_num [unit,tick]))
  apply measure_near
  · rw [Pane.area,div_mul_cancel₀ _ pi_pos.ne']
    exact z.mono (by norm_num)
  · rw [Pane.area,abs_div,abs_mul,abs_of_pos pi_pos,div_le_iff₀ pi_pos]
    exact (mul_le_mul x y (abs_nonneg _) (by norm_num)).trans (by linarith only [pi_gt_three])

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
