import N18.Radial.ChartCurvatureTrack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Chord

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {U : Set ℝ}

theorem pair_under {F D : ℝ → Ω × Bool → ℝ} (h : ∀ b,
    UnderIntegral μ U (fun x i => F x (i,b)) (fun x i => D x (i,b))) :
    UnderIntegral (both μ) U F D := by
  refine ⟨?_,fun x hx => integrable_both.mpr
    ⟨(h true).source x hx,(h false).source x hx⟩,
    fun x hx => integrable_both.mpr ⟨(h true).target x hx,(h false).target x hx⟩,
    ?_,fun x hx i => (h i.2).diff x hx i.1⟩
  · intro x hx
    have he : F x = fun i => if i.2 then F x (i.1,true) else F x (i.1,false) := by
      funext ⟨i,b⟩; cases b <;> rfl
    rw [he]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      (((h true).meas x hx).comp measurable_fst) (((h false).meas x hx).comp measurable_fst)
  · obtain ⟨B,i,j⟩ := (h true).bound
    obtain ⟨C,k,l⟩ := (h false).bound
    refine ⟨fun t => if t.2 then B t.1 else C t.1,integrable_both.mpr ⟨i,k⟩,?_⟩
    rintro x hx ⟨a,b⟩
    cases b
    · exact l x hx a
    · exact j x hx a

theorem sign_under {F D : ℝ → Ω → ℝ} (h : UnderIntegral μ U F D)
    {s : Ω → ℝ} (hs : Measurable s) (ht : ∀ i, |s i| ≤ 1) :
    UnderIntegral μ U (fun x i => s i * F x i) (fun x i => s i * D x i) := by
  obtain ⟨B,i,j⟩ := h.bound
  refine ⟨fun x hx => hs.mul (h.meas x hx),fun x hx => times_sign hs ht (h.source x hx),
    fun x hx => times_sign hs ht (h.target x hx),⟨B,i,?_⟩,
    fun x hx a => (h.diff x hx a).const_mul _⟩
  intro x hx a
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ht a)).trans (j x hx a)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
