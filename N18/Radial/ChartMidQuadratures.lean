import N18.Radial.ChartMidHinge
import N18.Radial.ChartMidCeiling

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → V n} {g : Ω → ℝ} {dual : Bool} {z : V n} {loss t R η : ℝ}

namespace Split

def Quadratures (F : Split n k m) (μ : Measure Ω) (f : Ω → V n) (g : Ω → ℝ) (dual : Bool)
    (z : V n) (loss t R η : ℝ) :=
  ∀ r ∈ Icc (0:ℝ) R, ∃ (a d δ : ℝ) (Y : Rect m (k+1))
      (B : Rect n (k+1)) (Q : Quad (n+1)),
    (r-a)^2 ≤ d^2 ∧ 0 ≤ δ ∧
    (∀ i j, |F.affine dual z t a Y i j - B i j| ≤ δ) ∧
    (∀ u : V k, normSq u ≤ 1 →
      hinge μ (fun x => inner (expanded f g x) (act (augment dual B) (head 1 u))) ≤
        Q.value (act (augment dual B) (head 1 u))) ∧
    ((Q.compose (augment dual B)).add (Quad.fee Y (F.response a Y) F.b)).Ceiling
      (F.base t + (a*a-d*d)/2 - η - allowance dual loss - 16*((k+1:ℝ)*δ))

theorem Quadratures.valid [IsFiniteMeasure μ] {F : Split n k m}
    (h : F.Quadratures μ f g dual z loss t R η)
    (hf : Finite μ f) (hg : Integrable g μ)
    (hm : μ.real Set.univ = 4) (hx : ∀ᵐ x ∂μ, l1 (f x) ≤ 4) :
    F.Cover μ f g dual z loss t R η := by
  intro r hr
  obtain ⟨a,d,δ,Y,B,Q,hrd,hd,he,hi,hc⟩ := h r hr
  refine ⟨a,d,hrd,?_⟩
  intro u hu
  refine ⟨act Y (head 1 u),?_⟩
  have t₁ := evaluation_round dual hf hg hm hx hd he hu
  rw [affine_act] at t₁
  have t₂ := hc.valid u hu
  rw [Quad.add_value,Quad.compose_value,Quad.fee_value,response_act] at t₂
  linarith only [t₁,t₂,hi u hu]

end Split

end Moment
end
end N18.Interpolation.Shells
