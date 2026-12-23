import N18.Radial.ChartTinyFocusChart

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

namespace Leg
variable (L : Leg) {Q : Scenario} {x : Table} {v : Axis → ℝ}

def rate (Q : Scenario) (R : Frame) :=
  Q.T.rate L.ring.C R L.choice Q.P Q.step

def otherRate (Q : Scenario) (R : Frame) :=
  Q.T.rate L.ring.C R (!L.choice) Q.P Q.step

def shift (T : Tilt) (R : Frame) := T.offset L.ring.C R L.ring.b

theorem residual (hL : L ∈ all) (h : x ∈ L.live Q.T) (hR : Interior x.1.1)
    (hv : ∀ i, Tiny.partner i → v i = 0) :
    Q.residual v x = max 0 (L.y Q.T x.1.1 * (Q.T.den L.choice * L.rate Q x.1.1)) +
      max 0 ((2*L.shift Q.T x.1.1 - Q.T.den L.choice * L.y Q.T x.1.1) * L.otherRate Q x.1.1) := by
  have hn : ¬primary x := by
    rw [h.1]
    exact (L.mem_iff.mp hL).2
  have hb : Q.T.branch L.ring.C x.1.1 L.ring.b L.choice = Q.T.radius L.ring.C x.1.1 :=
    (L.branch h.2.2.1).trans (L.ring.radius Q.T x.1.1 h.2.1.1).symm
  have hg := Q.T.split_branch L.ring.C x.1.1 L.ring.b hb hR Q.P Q.nz
  rw [Scenario.residual,debit,bill_partner hv hn,mul_zero,sub_zero]
  rw [congrArg Q.f h.1,Q.price hR,hg,L.ring.radius Q.T x.1.1 h.2.1.1]
  rw [rate,otherRate,shift,← mul_assoc (L.y Q.T x.1.1),
    mul_comm (L.y Q.T x.1.1) (Q.T.den L.choice),← L.lead hL h]
  ring_nf

theorem rate_bound (hL : L ∈ all) (h : x ∈ L.live Q.T) (hR : Interior x.1.1)
    (hv : ∀ i, Tiny.partner i → v i = 0) {A : ℝ}
    (ha : A ≤ Q.T.den L.choice * L.rate Q x.1.1) :
    A * L.y Q.T x.1.1 ≤ Q.residual v x := by
  rw [L.residual hL h hR hv,mul_comm A]
  exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left ha (L.y_mem hL h).1.le).trans
    (le_max_right ..)) (le_max_left ..)

/-- Both branches pay at least twice the lower shift times any common
nonnegative lower slope. The claim also holds when the second branch is inactive. -/
theorem offset_bound (hL : L ∈ all) (h : x ∈ L.live Q.T) (hR : Interior x.1.1)
    (hv : ∀ i, Tiny.partner i → v i = 0) {d r : ℝ} (hd : d ≤ L.shift Q.T x.1.1)
    (hr : 0 ≤ r) (ha : r ≤ L.rate Q x.1.1) (hb : r ≤ L.otherRate Q x.1.1) :
    2*d*r ≤ Q.residual v x := by
  rw [L.residual hL h hR hv]
  let u := Q.T.den L.choice * L.y Q.T x.1.1
  let w := 2*L.shift Q.T x.1.1 - u
  have hh : 2*d ≤ max 0 u + max 0 w := by
    linarith only [hd,le_max_right 0 u,le_max_right 0 w,show w = 2*L.shift Q.T x.1.1 - u from rfl]
  refine le_trans (mul_le_mul_of_nonneg_right hh hr) ?_
  rw [mul_comm _ r,mul_add]
  have e : L.y Q.T x.1.1 * (Q.T.den L.choice * L.rate Q x.1.1) = u*L.rate Q x.1.1 := by
    unfold u; ring
  rw [e]
  exact add_le_add (ramp_le u (fun _ => ha)) (ramp_le w (fun _ => hb))

end Leg

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
