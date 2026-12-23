import N18.Radial.ChartCurvatureSweep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

namespace Sweep

def Covers (S : Sweep) (P : Bool → Bool → Box.Three) : Prop :=
  ∀ c y : ℝ, |c| < 1 → c ∈ Icc (S.c0:ℝ) S.c1 → Real.sin y ∈ Icc (S.t0:ℝ) S.t1 →
    0 ≤ Real.cos y → bill P S.tilt S.d c y ≤ S.cap

theorem sound {S : Sweep} {P : Bool → Bool → Box.Three}
    (h : S.check (metrics P) = true) : S.Covers P := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨m,n,t0,t1,c0,c1⟩,ok⟩ := h
  intro c y hc hv ht hy
  obtain ⟨i,hi,hs⟩ := exists_bin S.lat m
    ((Rat.cast_le.mpr t0).trans ht.1) (ht.2.trans (Rat.cast_le.mpr t1))
  obtain ⟨j,hj,hw⟩ := exists_bin S.bias n
    ((Rat.cast_le.mpr c0).trans hv.1) (hv.2.trans (Rat.cast_le.mpr c1))
  have o := ok i hi
  have h₁ := Rat.cast_le.mp (ht.1.trans hs.2)
  have h₂ := Rat.cast_le.mp (hs.1.trans ht.2)
  rw [lane,if_neg (not_or.mpr ⟨not_lt.mpr h₁,not_lt.mpr h₂⟩)] at o
  have z := List.all_eq_true.mp o j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at z
  have x : (S.piece i j).Contains S.d c y := makeRect_ok hc hw hs hy
  exact (Rect.ceiling_ok P S.tilt x z.1).trans ((real_le z.2).trans
    (Fixed.Series.coefficient_ok S.cap).1)

end Sweep

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
