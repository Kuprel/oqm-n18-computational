import N18.Radial.ChartMidScaled

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


namespace Envelope

def budget (ε L a b t : ℝ) := ε * (a*L^2 + 2*|b| * L + 4*t)

def bill {n : ℕ} (G : Rect n n) (p w : V n) (ε L a b t : ℝ) :=
  a * cross G p p + b * cross G p w + t * cross G w w + budget ε L a b t

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → V n} {G : Rect n n} {A ε L d top a : ℝ} {w p : V n}

theorem enclosure (h : Local μ f G w A ε) (flip : Bool) (hd : 0 < d)
    (ht : ∀ᵐ x ∂μ, dir flip * inner (f x) p ≤ top)
    (ha : A * factor d top ≤ a) (hn : 0 ≤ a) (hp : l1 p ≤ L) :
    hinge μ (fun x => inner (f x) p) ≤
      bill G p w ε L a (slope flip A d a) (a*d^2) := by
  have s : Second μ f (fun i j => ∫ x, f x i * f x j ∂μ) := ⟨h.products,fun _ _ => rfl⟩
  have e := integral_le flip h.area hd ht ha (h.finite.dot p) (s.dot_int p)
  have u := mul_le_mul_of_nonneg_left (h.square hp) hn
  have v := h.linear hp (slope flip A d a)
  have z := mul_le_mul_of_nonneg_left h.constant (mul_nonneg hn (sq_nonneg d))
  apply le_of_mul_le_mul_left _ h.area
  unfold bill budget
  linarith only [e,u,v,z]

end Envelope

end Moment
end
end N18.Interpolation.Shells
