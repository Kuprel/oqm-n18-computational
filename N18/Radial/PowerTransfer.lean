import N18.Radial.PowerProjection

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Power

theorem response_int (w v : Direction) (k : Bool) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun R => f (dot w (axis R))*sign (reply k (dot v (axis R)))) uniform :=
  sign_integrable (obs.int_proj w hf) ((reply_meas k).comp (obs.proj v))

theorem single (k : Bool) (w v : Direction) (n : ℕ) :
    (∫ R, (dot w (axis R))^n*sign (reply k (dot v (axis R))) ∂uniform) =
      val (dot w v) (projected k n) := by
  obtain ⟨s,hs⟩ := flatten_exists w v
  rw [projected_eval k n s _ hs]
  exact flatten w v hs (fun x z => x^n*sign (reply k z))

theorem image_eval (k : Bool) (w v : Direction) (n : ℕ) (p : P) :
    (∫ R, ((dot w (axis R))^n*val (dot w (axis R)) p)*
      sign (reply k (dot v (axis R))) ∂uniform) =
      val (dot w v) (image k n p) := by
  induction p generalizing n with
  | nil => simp [image,val]
  | cons a p ih =>
    have h₁ := response_int w v k (f := fun x => x^n) (continuous_id.pow n)
    have h₂ := response_int w v k (f := fun x => x^(n+1)*val x p)
      ((continuous_id.pow (n+1)).mul (cont p))
    have e (x r : ℝ) : (x^n*val x (a::p))*r =
        (a:ℝ)*(x^n*r)+(x^(n+1)*val x p)*r := by
      rw [val,pow_succ]
      ring
    simp_rw [e]
    rw [integral_add (h₁.const_mul _) h₂,integral_const_mul,single,ih,image_step]

theorem transform (k : Bool) (w v : Direction) (p : P) :
    (∫ R, val (dot w (axis R)) p * sign (reply k (dot v (axis R))) ∂uniform) =
      val (dot w v) (image k 0 p) := by
  simpa only [pow_zero,one_mul] using image_eval k w v 0 p

def matchTest (p q : P) : Bool := eq (image false 0 p) (image true 0 q)

theorem transfer_of_check {p q : P} (h : matchTest p q = true) :
    Transfer uniform axis (fun x => val x p) (fun x => val x q) := by
  intro w v
  exact (transform false w v p).trans
    ((same (dot w v) (p:=image false 0 p) (q:=image true 0 q) h).trans
      (transform true w v q).symm)

end Power

end
end N18.Interpolation.LabelLaw.Ball
