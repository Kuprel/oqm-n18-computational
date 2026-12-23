import N18.Radial.ChartCurvatureCeiling

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

theorem exists_bin (u : ℕ → ℚ) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (h₀ : (u 0:ℝ) ≤ x) (h₁ : x ≤ u n) :
    ∃ i < n, x ∈ Icc (u i:ℝ) (u (i+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (u n:ℝ) x with v|v
    · exact ⟨n,Nat.lt_succ_self _,v,h₁⟩
    · have h : 0 < n := by
        by_contra! g
        have e : n = 0 := by omega
        exact (not_lt_of_ge h₀) (e ▸ v)
      obtain ⟨i,a,b⟩ := ih h v.le
      exact ⟨i,Nat.lt_succ_of_lt a,b⟩

def box (a b : ℚ) := (Fixed.Series.coefficient a).hull (Fixed.Series.coefficient b)

theorem box_ok {a b : ℚ} {x : ℝ} (h : x ∈ Icc (a:ℝ) b) : (box a b).Holds x :=
  ⟨((Fixed.Series.coefficient_ok a).hull_left _).1.trans h.1,
   h.2.trans ((Fixed.Series.coefficient_ok b).hull_right _).2⟩

def makeRect (d a b l u : ℚ) : Rect :=
  let t := box l u
  ⟨Fixed.Series.coefficient d,box a b,t,(one.sub (t.mul t)).sqrt0⟩

theorem makeRect_ok {d a b l u : ℚ} {c y : ℝ} (hc : |c| < 1)
    (h : c ∈ Icc (a:ℝ) b) (g : Real.sin y ∈ Icc (l:ℝ) u) (hy : 0 ≤ Real.cos y) :
    (makeRect d a b l u).Contains d c y := by
  have e := box_ok g
  refine ⟨Fixed.Series.coefficient_ok _,box_ok h,e,?_,hc⟩
  have v := one_ok.sub (e.mul e)
  rw [← sq,← Real.cos_sq'] at v
  simpa only [Real.sqrt_sq hy, makeRect] using (v.sqrt0 (sq_nonneg _))

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
