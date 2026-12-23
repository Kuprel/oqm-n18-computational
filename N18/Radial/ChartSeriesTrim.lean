import N18.Radial.ChartSeriesHalf

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


def full : Interval := ⟨0,unit⟩

theorem full_ok {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : full.Holds x := by
  have z : real 0 = 0 := by simp [real]
  have u : real unit = 1 := div_self unit_cast.ne'
  simpa only [full,Holds,z,u] using h

def truncate : ℕ → List Interval → List Interval
  | 0,p => [evaluate full p]
  | _+1,[] => []
  | k+1,a::p => a :: truncate k p

theorem truncate_ok (n : ℕ) {p : List Interval} {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (h : Covers p x y) : Covers (truncate n p) x y := by
  induction n generalizing p y with
  | zero => exact ⟨y,0,evaluate_ok (full_ok hx) h,rfl,by ring⟩
  | succ k ih =>
    cases p with
    | nil => exact h
    | cons a p =>
      obtain ⟨u,v,hu,hv,rfl⟩ := h
      exact ⟨u,v,hu,ih hv,rfl⟩

theorem reduce_ok {p : List Interval} {x y : ℝ} (h : Covers p x y)
    {k : ℤ} (hk : 0 < k) : Covers (p.map (fun v => v.quo k)) x (y/k) := by
  induction p generalizing y with
  | nil =>
    change y = 0 at h
    change y / (k:ℝ) = 0
    rw [h,zero_div]
  | cons a p ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := h
    exact ⟨_,_,hu.quo hk,ih hv,by ring⟩

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
