import N18.Radial.ChartMidProjection
import N18.Radial.ChartMidCertify

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh Real

namespace Site

variable (w : Site)
def due (x : Table) := w.cost x.1.2 x.2 (latitude x.1.1) (longitude x.1.1)
def pay (p : V 89) (x : Table) :=
  max (Shells.inner (expanded vector w.due x) p) 0

theorem pay_nonneg (p : V 89) (x : Table) : 0 ≤ w.pay p x := le_max_right _ _

variable {w}
theorem due_int (h : w.Valid) : Integrable w.due tableLaw := (w.surface h).integrable
theorem due_unit (h : w.Valid) : (∫ x, w.due x ∂tableLaw) = 1 := (w.surface h).unit

theorem pay_int (h : w.Valid) (p : V 89) : Integrable (w.pay p) tableLaw := by
  have h₁ : Moment.Finite tableLaw (expanded vector w.due) := by
    intro i
    cases i using Fin.cases with
    | zero => exact due_int h
    | succ i => exact vector_finite i
  exact (h₁.dot p).sup (integrable_zero _ _ _)

theorem pay_frame (h : w.Valid) (p : V 89) (s b : Bool) :
    Integrable (fun R => w.pay p (tag s b R)) uniform := by
  have t := pay_int h p
  rw [tableLaw,integrable_both,integrable_both,integrable_both] at t
  cases s <;> cases b
  · exact t.2.2
  · exact t.1.2
  · exact t.2.1
  · exact t.1.1

end Site

namespace Strip
variable (L : Strip) (k : Choice) (w : Site)

theorem observe_le {p : V 89} (hp : p 0 = -1) {R : Frame} (hs : L.supports R) :
    w.pay p (tag L.straight L.positive R) ≤
      max (Shells.inner (L.observe k w R) (L.restrictVec p)) 0 := by
  unfold Site.pay
  refine max_le_max ?_ le_rfl
  rw [inner_comm,expanded,head_dot,hp,observe,localVec,
    inner_comm (head _ _),head_dot]
  change -1 * w.cost L.straight L.positive (latitude R) (longitude R) +
      Shells.inner (tail p) (vector (tag L.straight L.positive R)) ≤
    p 0 * (L.branch k).level w (latitude R) (longitude R) +
      Shells.inner (tail p ∘ L.slot) (L.waves (latitude R) (longitude R))
  rw [hp,inner_comm (tail p),inner_comm (tail p ∘ L.slot),L.waves_dot R hs]
  exact add_le_add (mul_le_mul_of_nonpos_left ((L.branch k).level_le w _ _) (by norm_num))
    le_rfl

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
