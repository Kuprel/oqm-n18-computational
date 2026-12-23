import N18.Radial.ChartLatitudeScalePanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta




open Real

theorem translated_layer {g : Base} {T : Tilt} (h : Setup g T) {B : Panel} (hb : B.good)
    {l u : ℚ} (hl : l < u) {z : ℝ} (hz : 0 ≤ z) (i : Axis) {f : ℝ} (hf : f ∈ Ioc 0 1)
    {F : Table → ℝ} {P Q : ℝ} (hQ : 0 ≤ Q)
    (hF : ∀ x ∈ (translated T B l u z).cut f, F x ≤ Cap.mid i x *
      max 0 (P-Q*(translated T B l u z).param x)) :
    Major ((translated T B l u z).cut f) F (((meters g B l u).cap i:ℝ)*gain P Q f/2) := by
  let Y := positionAt g B l u
  let r := ratios Y.f Y.z
  let H := (billable B Y i.1:ℝ)
  have hn : 0 ≤ H := by unfold H; exact_mod_cast billable_nn B Y i.1
  by_cases hm : ((panel T B l u).cut 1).Nonempty
  · obtain ⟨y,hy⟩ := hm
    have he := projected h B l u
    refine translated_lift hl hz i hf hQ hF (periodic r i.2.2)
      (periodic_cont ..) (periodic_nn (bounds_ok ..) _) hn ?_ ?_
    · intro x hx
      have hz := sight h hb hx.1.1
      have hR := hx.1.2
      have e := B.sector.tag_eq _ hx.1.1
      have hm : Cap.mid i x = Bank.hat i.1 B.ring.C.straight B.ring.b (Hats.height x.1.1) *
          Cap.shape i.2.2 (Phase.x x.1.1 ^ 2) := by
        exact (congrArg (Cap.mid i) e).trans (Cap.mid_eq _ _ _ hR)
      rw [hm]
      have z : Y.z.interval.Holds (Hats.height x.1.1) := he.z.symm ▸ hz.z
      have a : Y.f.interval.Holds (rect T.rot x.1.1).1 := he.f.symm ▸ hz.r
      have hs : 0 ≤ Cap.shape i.2.2 (Phase.x x.1.1 ^ 2) := by
        rw [← longitude_eq,← show π*(longitude x.1.1/π)=longitude x.1.1 from
          mul_div_cancel₀ _ Real.pi_pos.ne']
        rw [← Cap.wave_eq i]
        exact Cap.wave_nn i _
      exact mul_le_mul ((billed_ok h hb hx).2 i.1) (angular hR a z _) hs hn
    have hk : g.ik.interval.Holds T.k⁻¹ := he.ik.symm ▸ (sight h hb hy.1.1).ik
    rw [meter_cap,Rat.cast_mul]
    have h₀ := (calibrated hb).amount hk r i.2.2 (u-l)
    rw [Rat.cast_sub] at h₀
    exact mul_le_mul_of_nonneg_left h₀ hn
  refine Major.widen (Major.none ?_) ?_
  · exact fun x hx => (hm ⟨x,translated_sub hl hz (Region.incl hf.2 hx)⟩).elim
  exact div_nonneg (mul_nonneg (by exact_mod_cast meter_nn g B l u i)
    (gain_nn hQ hf.1.le)) (by norm_num)

variable {g : Base} {T : Tilt} {B : Panel} {l u : ℚ}

theorem translated_good (h : Setup g T) (hb : B.good)
    (hl : l < u) {z : ℝ} (hz : 0 ≤ z) {a b : ℚ} (ha : 0 ≤ a) (h₁ : a ≤ b) {d : Table → ℝ}
    (hd : ∀ x ∈ (translated T B l u z).cut 1, line a b ((translated T B l u z).param x) ≤ d x) :
    (translated T B l u z).Good d ⟨meters g B l u,a,b,1⟩ := by
  refine ⟨ha,h₁,by simp,meter_nn g B l u,hd,?_,?_⟩
  · intro p x hx
    have hz := (billed_ok h hb (translated_sub hl hz hx)).1.upper hx.1.2 p
    exact le_trans (le_of_eq (congrArg (bill mark (vector p)) (B.sector.tag_eq _ hx.1.1))) hz
  intro i f hf F P Q hQ hF
  exact translated_layer h hb hl hz i hf hQ hF


end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
