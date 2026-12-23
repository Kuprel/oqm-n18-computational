import N18.Radial.ChartTinyArchLightMask

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Light
open Arch.Directed

open Real

theorem refined {g : Base} {T : Tilt} (h : Setup g T) {B : Panel} (hb : B.good)
    {l u : ℚ} (hl : l < u) (i : Axis) {f : ℝ} (hf : f ∈ Ioc 0 1)
    {F : Table → ℝ} {P Q : ℝ} (hQ : 0 ≤ Q)
    (hF : ∀ x ∈ (panel T B l u).cut f, F x ≤ Cap.mid i x *
      max 0 (P-Q*(panel T B l u).param x)) :
    Major ((panel T B l u).cut f) F (((aligned g B l u).cap i:ℝ)*gain P Q f/2) := by
  rcases le_total ((meters g B l u).cap i) (allowance g B l u i) with ho | hn'
  · rw [cap_min,min_eq_left ho]
    exact layer h hb hl i hf hQ hF
  let Y := positionAt g B l u
  let r := Glint.ratios Y.f Y.z
  let q := Glint.tune Y.weights
  have hq : 0 < q := Glow.tune_pos _
  let w := (Glint.weight r q i.2.2 : ℝ)
  have hw : 0 ≤ w := Rat.cast_nonneg.mpr (Glow.weight_pos _ _ hq _).le
  let H := (billable B Y i.1:ℝ)
  have hn : 0 ≤ H := by unfold H; exact_mod_cast billable_nn B Y i.1
  by_cases hm : ((panel T B l u).cut 1).Nonempty
  · obtain ⟨y,hy⟩ := hm
    have he := projected h B l u
    refine panel_lift hl i hf hQ hF (periodic (Glint.source r q i.2.2) (Glint.index r i.2.2))
      (periodic_cont ..) (Glow.nonnegative r q i.2.2) (mul_nonneg hn hw) ?_ ?_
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
      rw [mul_assoc]
      exact mul_le_mul ((billed_ok h hb hx).2 i.1) (Glow.angular hR a z hq _) hs hn
    have hk : g.ik.interval.Holds T.k⁻¹ := he.ik.symm ▸ (sight h hb hy.1.1).ik
    have h₀ := (calibrated hb).amount hk (Glint.source r q i.2.2) (Glint.index r i.2.2) (u-l)
    rw [Rat.cast_sub] at h₀
    rw [cap_min,min_eq_right hn',allowance,Rat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hn
    refine le_trans (mul_le_mul_of_nonneg_left h₀ hw) ?_
    have hc : ((Glow.glazed g B l u).e.mass.get i.2.2 : ℝ) ≤ ceiling g B l u i.2.2 :=
      Rat.cast_le.mpr (ceiling_ge ..)
    rw [Glow.checks,Rat.cast_mul] at hc
    exact hc
  refine Major.widen (Major.none ?_) ?_
  · exact fun x hx => (hm ⟨x,Region.incl hf.2 hx⟩).elim
  exact div_nonneg (mul_nonneg (by exact_mod_cast aligned_nn g B l u i)
    (gain_nn hQ hf.1.le)) (by norm_num)


end Light
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
