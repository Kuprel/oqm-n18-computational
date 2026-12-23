import N18.Radial.ChartMidRound

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k : ℕ} {P B : Rect n (k+1)} {δ : ℝ} {u : V k}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → V n} {g : Ω → ℝ}

theorem bounded_hinge {a b : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    {L : ℝ} (hl : 0 ≤ L) (hm : μ.real Set.univ = 4) (h : ∀ᵐ x ∂μ, a x - b x ≤ L) :
    hinge μ a ≤ hinge μ b + 4*L := by
  have u : Integrable (fun x => max (a x) 0) μ := ha.sup (integrable_zero _ _ _)
  have v : Integrable (fun x => max (b x) 0) μ := hb.sup (integrable_zero _ _ _)
  have q : (∫ x, max (a x) 0 ∂μ) ≤ ∫ x, max (b x) 0 + L ∂μ := by
    refine integral_mono_ae u (v.add (integrable_const _)) ?_
    filter_upwards [h] with x hx
    exact max_le (by linarith only [hx,le_max_left (b x) 0])
      (add_nonneg (le_max_right _ _) hl)
  rw [integral_add v (integrable_const _),integral_const,smul_eq_mul,hm] at q
  exact q

def expanded (f : Ω → V n) (g : Ω → ℝ) := fun x => head (g x) (f x)

omit [IsFiniteMeasure μ] in
theorem augmented_hinge (dual : Bool) (B : Rect n (k+1)) (u : V k) :
    evaluation μ f g (act B (head 1 u)) dual =
      hinge μ (fun x => inner (expanded f g x) (act (augment dual B) (head 1 u))) := by
  simp only [evaluation,expanded,augment_eval]

theorem evaluation_round (dual : Bool) (hf : Finite μ f) (hg : Integrable g μ)
    (hm : μ.real Set.univ = 4) (hx : ∀ᵐ x ∂μ, l1 (f x) ≤ 4)
    (hδ : 0 ≤ δ) (h : ∀ i j, |P i j - B i j| ≤ δ) (hu : normSq u ≤ 1) :
    evaluation μ f g (act P (head 1 u)) dual ≤
      hinge μ (fun x => inner (expanded f g x) (act (augment dual B) (head 1 u))) +
        16*((k+1:ℝ)*δ) := by
  rw [← augmented_hinge,show (16:ℝ)*((k+1:ℝ)*δ) = 4*(4*((k+1:ℝ)*δ)) by ring]
  have r : Integrable (fun x => if dual then g x else -g x) μ := by
    cases dual
    · exact hg.neg
    · exact hg
  refine bounded_hinge ((hf.dot _).add r) ((hf.dot _).add r) (by positivity) hm ?_
  filter_upwards [hx] with x hxx
  simp only [Pi.add_apply,add_sub_add_right_eq_sub]
  exact rounded_dot hδ h hu hxx

end Moment
end
end N18.Interpolation.Shells
