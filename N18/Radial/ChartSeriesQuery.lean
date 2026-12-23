import N18.Radial.ChartSeriesBuild

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


namespace Tree
variable {X : Interval} {x : ℝ}

def query (fine : Bool) : Tree → Interval → Interval
  | .leaf v p,B => if fine then evaluate B.clamp p else v
  | .node v l r,B =>
    if B.a ≤ 0 ∧ unit ≤ B.b then v else
    let T := B.two
    if T.b ≤ unit then query fine l T
    else if unit ≤ T.a then query fine r (T.sub one)
    else (query fine l T).hull (query fine r (T.sub one))

theorem first {A : Interval} {t : ℝ} (h : A.Holds t) (he : A.b ≤ unit) : t ≤ 1 :=
  h.2.trans ((real_le he).trans_eq (div_self unit_cast.ne'))

theorem second {A : Interval} {t : ℝ} (h : A.Holds t) (he : unit ≤ A.a) : 1 ≤ t :=
  le_trans (by rw [← show real unit = 1 from div_self unit_cast.ne']; exact real_le he) h.1

theorem query_ok (fine : Bool) {T : Tree} {y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (b : X.Holds x) (h : T.Fits x y) : (T.query fine X).Holds y := by
  induction T generalizing X x with
  | leaf v p =>
    rw [query]
    split
    · exact evaluate_ok (b.clamp hx) h.2
    · exact h.1
  | node v l r ih jh =>
    have left (e : x ≤ 1/2) : (l.query fine X.two).Holds y :=
      ih ⟨by linarith only [hx.1],by linarith only [e]⟩ b.two (h.2.1 e)
    have right (e : 1/2 ≤ x) : (r.query fine (X.two.sub one)).Holds y :=
      jh ⟨by linarith only [e],by linarith only [hx.2]⟩ (b.two.sub one_ok) (h.2.2 e)
    simp only [query]
    split
    · exact h.1
    · split
      · next w => exact left (by linarith only [first b.two w])
      · split
        · next w => exact right (by linarith only [second b.two w])
        · rcases le_total x (1/2) with a|a
          · exact (left a).hull_left _
          · exact (right a).hull_right _

end Tree
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
