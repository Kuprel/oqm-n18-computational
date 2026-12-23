import N18.Radial.ChartMomentBand

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → V n} {h d : Ω → ℝ}

def vecInt (μ : Measure Ω) (f : Ω → V n) (B : Set Ω) : V n :=
  fun i => ∫ x in B, f x i ∂μ

def Finite (μ : Measure Ω) (f : Ω → V n) := ∀ i, Integrable (fun x => f x i) μ

theorem Finite.dot (hf : Finite μ f) (p : V n) :
    Integrable (fun x => inner (f x) p) μ :=
  integrable_finsetSum _ fun i _ => (hf i).mul_const _

theorem Finite.eval (hf : Finite μ f) (B : Set Ω) (p : V n) :
    inner (vecInt μ f B) p = ∫ x in B, inner (f x) p ∂μ := by
  unfold inner vecInt
  rw [integral_finsetSum _ fun i _ => ((hf i).mul_const (p i)).integrableOn]
  simp only [integral_mul_const]

def hinge (μ : Measure Ω) (h : Ω → ℝ) := ∫ x, max (h x) 0 ∂μ

theorem hinge_le (hh : Integrable h μ) (B : Set Ω) :
    (∫ x in B, h x ∂μ) ≤ hinge μ h := by
  have hi : Integrable (fun x => max (h x) 0) μ := hh.sup (integrable_zero _ _ _)
  exact (integral_mono hh.integrableOn hi.integrableOn (fun _ => le_max_left _ _)).trans
    (setIntegral_le_integral hi (ae_of_all _ fun _ => le_max_right _ _))

def evaluation (μ : Measure Ω) (f : Ω → V n) (g : Ω → ℝ) (p : V n) (s : Bool) :=
  hinge μ fun y => inner (f y) p + (if s then g y else -g y)

theorem from_below (hf : Finite μ f) (hd : Integrable d μ) (hh : Integrable h μ)
    (hlo : h ≤ᵐ[μ] d) (p : V n) (B : Set Ω) :
    inner (vecInt μ f B) p - (∫ y in B, d y ∂μ) ≤ evaluation μ f h p false := by
  have u := integral_mono_ae hh.integrableOn hd.integrableOn (ae_restrict_of_ae (s:=B) hlo)
  have a := hinge_le ((hf.dot p).add hh.neg) B
  simp only [Pi.add_apply,Pi.neg_apply] at a
  rw [integral_add (hf.dot p).integrableOn (show IntegrableOn (fun x => -h x) B μ from hh.neg.integrableOn),integral_neg] at a
  rw [hf.eval]
  refine (sub_le_sub_left u _).trans ?_
  rw [sub_eq_add_neg]
  exact a

theorem from_above (hf : Finite μ f) (hd : Integrable d μ) (hh : Integrable h μ)
    (hlo : h ≤ᵐ[μ] d) (mass : (∫ x, d x ∂μ) = 1) {loss : ℝ}
    (he : 1 - (∫ x, h x ∂μ) ≤ loss) (p : V n) (B : Set Ω) :
    inner (vecInt μ f B) p + (∫ y in B, d y ∂μ) ≤ evaluation μ f h p true + loss := by
  have v := setIntegral_le_integral (s:=B) (hd.sub hh) (by filter_upwards [hlo] with x hx; exact sub_nonneg.mpr hx)
  simp only [Pi.sub_apply] at v
  rw [integral_sub hd.integrableOn hh.integrableOn,integral_sub hd hh,mass] at v
  have a := hinge_le ((hf.dot p).add hh) B
  simp only [Pi.add_apply] at a
  rw [integral_add (hf.dot p).integrableOn hh.integrableOn] at a
  rw [hf.eval]
  change _ ≤ hinge μ ((fun x => inner (f x) p) + h) + loss
  linarith only [a,v,he]

end Moment
end
end N18.Interpolation.Shells
