import N18.Radial.ChartSeriesEval

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


def mapHalf (b : Bool) (x : ℝ) := if b then (1+x)/2 else x/2

def push (b : Bool) : Interval → List Interval → List Interval
  | a,[] => [a]
  | a,c::p =>
    let k := c.quo 2
    (if b then a.add k else a) :: push b k p

def rebase (b : Bool) : List Interval → List Interval
  | [] => []
  | a::p => push b a (rebase b p)

theorem push_ok (b : Bool) {x c y : ℝ} {a : Interval} {p : List Interval}
    (ha : a.Holds c) (hp : Covers p x y) :
    Covers (push b a p) x (c+mapHalf b x*y) := by
  induction p generalizing c y a with
  | nil =>
    change y = 0 at hp
    exact ⟨_,0,ha,rfl,by rw [hp]; ring⟩
  | cons u p ih =>
    obtain ⟨v,w,hu,hw,rfl⟩ := hp
    have hk : (u.quo 2).Holds (v/2) := hu.half
    have l := ih hk hw
    cases b
    · refine ⟨_,_,ha,l,?_⟩
      rw [mapHalf]
      simp only [Bool.false_eq_true,if_false]
      ring
    · refine ⟨_,_,ha.add hk,l,?_⟩
      simp only [mapHalf,if_true]
      ring

theorem rebase_ok (b : Bool) {x y : ℝ} {p : List Interval}
    (h : Covers p (mapHalf b x) y) : Covers (rebase b p) x y := by
  induction p generalizing y with
  | nil => exact h
  | cons a p ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := h
    exact push_ok b hu (ih hv)

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
