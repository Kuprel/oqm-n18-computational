import N18.Radial.ChartLatitudeRate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Peak
open Chart.Latitude Mesh Tiny North Fixed Fixed.Interval Fixed.Series 


/-- Multiplying the global rate 19/25 by 13/5 covers twice 247/250.
This admits a larger local floor when both branches are near the origin. -/
def Strong (T : Tilt) (R : Frame) (a : Bool) (r : ℝ) : Prop :=
  0 ≤ branchMass T a R → branchMass T a R ≤ 13/5 * (T.c*Hats.height R) →
    r ≤ T.rate .axis R a Source.inner (3/50)

variable {p t : ℝ}

def state (hp : p ∈ Icc (201/400:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1) : Tilt :=
  ⟨bias p,t,by unfold bias; constructor <;> linarith [hp.1,hp.2],ht⟩

theorem positive_branch (T : Tilt) {R : Frame} (hR : Interior R) (a : Bool)
    {r : ℝ} (strong : Strong T R a r) (hr : 0 ≤ r)
    (bound : branchMass T a R ≤ 13/5*(T.c*Hats.height R)) :
    r * branchMass T a R ≤
      max 0 (raw (Chart.initial T.t).shape high.shape true (3/50)
          (T.c/(3/50)) T.c T.t a (latitude R) (longitude R)) := by
  rcases le_total (branchMass T a R) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hr h).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  change _ ≤ raw (Chart.initial T.t).shape Source.inner.law.shape true _ _ _ _ _ _ _
  rw [raw_axis T hR a Source.inner (by norm_num),mul_comm r]
  exact mul_le_mul_of_nonneg_left (strong h bound) h

theorem floor_improved (hp : p ∈ Icc (201/400:ℝ) (53/100))
    (ht : t ∈ Icc (0:ℝ) 1) {R : Frame} (hR : Interior R)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) (247/250))
    (strong : ∀ a, Strong (state hp ht) R a r) :
    (2*r)*bias p * Hats.height R ≤
      surface high (3/50) (bias p) t true true (latitude R) (longitude R) := by
  let T := state hp ht
  have hc : 0 ≤ bias p*Hats.height R := mul_nonneg T.bias.1 (abs_nonneg _)
  have base := North.inner_bound ht hR (by linarith only [hp.1]) hp.2
  rcases le_total (13/5*(bias p*Hats.height R))
    (bias p*Hats.height R + |beam (bias p) t R|) with h|h
  · apply le_trans _ base
    linarith only [le_max_right (2*(bias p*Hats.height R))
      (bias p*Hats.height R + |beam (bias p) t R|), h, hc,
      mul_le_mul_of_nonneg_right hr.2 hc]
  have h₀ : branchMass T true R ≤ 13/5*(T.c*Hats.height R) := by
    simpa only [T,branchMass,state,sign,if_true,one_mul] using
      (add_le_add_right (le_abs_self (beam (bias p) t R)) (bias p*Hats.height R)).trans h
  have h₁ : branchMass T false R ≤ 13/5*(T.c*Hats.height R) := by
    simpa only [T,branchMass,state,sign,Bool.false_eq_true,if_false,neg_one_mul] using
      (add_le_add_right (neg_le_abs (beam (bias p) t R)) (bias p*Hats.height R)).trans h
  have v := add_le_add (positive_branch T hR true (strong true) hr.1 h₀)
    (positive_branch T hR false (strong false) hr.1 h₁)
  simp only [T,branchMass,state,surface,density,sign,Bool.false_eq_true,if_true,if_false,
    one_mul,neg_one_mul] at v ⊢
  linarith only [v]

end Chart.First.Inland.Peak
end
end N18.Interpolation.LabelLaw.Ball
