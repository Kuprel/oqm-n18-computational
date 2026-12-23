import N18.Radial.ChartMomentIntegral

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → V n} {h d : Ω → ℝ}

namespace Split
variable (F : Split n k m)

def oriented (F : Split n k m) (dual : Bool) (z p : V n) : V n :=
  if dual then p - act F.K z else p

def charge (K : Rect n n) (dual : Bool) (x z : V n) (value : ℝ) :=
  if dual then cross K x z - value else value

def allowance (dual : Bool) (loss : ℝ) : ℝ := if dual then loss else 0

theorem estimate (hf : Finite μ f) (hd : Integrable d μ) (hh : Integrable h μ)
    (hlo : h ≤ᵐ[μ] d) (mass : (∫ x, d x ∂μ) = 1) {loss : ℝ}
    (he : 1 - (∫ x, h x ∂μ) ≤ loss) (p z : V n) (B : Set Ω) (dual : Bool) :
    inner (vecInt μ f B) p - charge F.K dual (vecInt μ f B) z (∫ y in B, d y ∂μ) ≤
    evaluation μ f h (F.oriented dual z p) dual + allowance dual loss := by
  cases dual
  · simpa only [charge,oriented,allowance,Bool.false_eq_true,if_false,add_zero]
      using from_below hf hd hh hlo p B
  · have e := from_above hf hd hh hlo mass he (p-act F.K z) B
    rw [dot_sub] at e
    simp only [oriented,charge,allowance,cross,if_true]
    linarith only [e]

/-- No cut appears in this condition. Each quadrature has to bound the
positive part for an entire ball of directions. -/
def Cover (μ : Measure Ω) (f : Ω → V n) (h : Ω → ℝ) (dual : Bool)
    (z : V n) (loss t R η : ℝ) :=
  ∀ r ∈ Icc (0:ℝ) R, ∃ a d : ℝ, (r-a)^2 ≤ d^2 ∧
    ∀ u : V k, normSq u ≤ 1 → ∃ y : V m,
      evaluation μ f h (F.oriented dual z (F.price t a u y)) dual -
        inner F.b (F.direction a u y) + normSq y/2 ≤
        F.base t + (a*a-d*d)/2 - η - allowance dual loss

variable {F : Split n k m} {dual : Bool} {z : V n} {loss t R η : ℝ}

theorem Cover.test (H : F.Cover μ f h dual z loss t R η)
    (hf : Finite μ f) (hd : Integrable d μ) (hh : Integrable h μ)
    (hlo : h ≤ᵐ[μ] d) (mass : (∫ x, d x ∂μ) = 1)
    (he : 1 - (∫ x, h x ∂μ) ≤ loss) (B : Set Ω) :
    F.Test (vecInt μ f B) (charge F.K dual (vecInt μ f B) z (∫ y in B, d y ∂μ)) t R η := by
  intro r hr
  obtain ⟨a,b,hs,hb⟩ := H r hr
  refine ⟨a,b,hs,?_⟩
  intro u hu
  obtain ⟨y,hy⟩ := hb u hu
  refine ⟨y,?_⟩
  have v := F.estimate hf hd hh hlo mass he (F.price t a u y) z B dual
  linarith only [hy,v]

end Split

end Moment
end
end N18.Interpolation.Shells
