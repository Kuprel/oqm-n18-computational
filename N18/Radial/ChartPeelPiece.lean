import N18.Radial.ChartPeelPrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


namespace BoxData
variable (D : BoxData) (B : Tiny.Panel) (W : Window) (v : Axis → ℚ) (l u : ℚ)

def endAt :=
  let a := D.lower W B.ring.C
  if 0 < a then barrier a (offset W B) (upper W B v) l u else max l u

def take (i : Axis) :=
  let X := D.frame B l u
  caps X B i * (max 0 (panelWeight X B) * (D.endAt B X v l u - l))

variable {D B W l u v} {Q : Scenario} {x : Table}

theorem end_ge : l ≤ D.endAt B W v l u := by
  simp only [endAt,barrier]
  split
  · split
    · exact le_rfl
    exact le_max_left _ _
  exact le_max_left _ _

theorem take_nn (i : Axis) : 0 ≤ D.take B v l u i :=
  mul_nonneg (le_max_left _ _) (mul_nonneg (le_max_left _ _) (sub_nonneg.mpr end_ge))

theorem capped (a : D.Good Q) (hl : 0 ≤ l) (hx : x ∈ target Q B (vector v) l u)
    (w : W.Holds Q.T x.1.1) :
    (B.strip Q.T).y x.1.1 ≤ (D.endAt B W v l u : ℝ) := by
  unfold endAt
  dsimp only
  split
  · rename_i hp
    rw [barrier_ok]
    have fee := upper_ok (B := B) w hx.2.1 (B.sector.tag_eq Q.T hx.1) v
    have o : (offset W B : ℝ) ≤ Q.T.offset B.ring.C x.1.1 B.ring.b := by
      rw [offset,unitQ_real]
      exact (w.offset B.ring.C B.ring.b).1
    have t : (0:ℝ) < D.lower W B.ring.C := by exact_mod_cast hp
    obtain ⟨e,g⟩ := surviving (Rat.cast_nonneg.mpr hl) hx t
      (a.lower w hx.2.1 B.ring.C) o fee
    rw [extent,if_neg e.not_gt]
    exact le_max_of_le_right (le_min hx.1.2.1.2 g)
  rw [Rat.cast_max]
  exact le_max_of_le_right hx.1.2.1.2

theorem take_ok (a : D.Good Q) (h : B.good) (hl : 0 ≤ l) (u : ℚ) (v : Axis → ℚ) :
    Charges (target Q B (vector v) l u) (vector (D.take B v l u)) := by
  let W := D.frame B l u
  let E := target Q B (vector v) l u
  by_cases ne : E.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have t := weight_ok (a.frame h hx) B
    have hl' : (l:ℝ) ≤ D.endAt B W v l u := Rat.cast_le.mpr end_ge
    have hh (i : Axis) : (0:ℝ) ≤ caps W B i := Rat.cast_nonneg.mpr (le_max_left _ _)
    have charge : Charges E (fun i => (caps W B i : ℝ) *
        ((B.strip Q.T).weight * ((D.endAt B W v l u:ℝ)-l))) := by
      refine narrow Q B (vector v) hl' hh ?_
      intro y hy
      have w := a.frame h hy
      exact ⟨⟨hy.1.2.1.1,capped a hl hy w⟩,caps_ok (B := B) w hy.2.1 (B.sector.tag_eq Q.T hy.1)⟩
    apply charge.widen
    intro i
    simp only [vector,take,Rat.cast_mul,Rat.cast_max,Rat.cast_sub,Rat.cast_zero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (t.trans (le_max_right _ _)) (sub_nonneg.mpr hl')) (hh i)
  intro i
  have empty : Major E (mark i) 0 := Major.none (fun y hy => (ne ⟨y,hy⟩).elim)
  exact empty.widen (Rat.cast_nonneg.mpr (take_nn i))

end BoxData

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball
