import N18.Radial.ChartTinyArchRiseLayer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Real
open Floe (Dilation larger fee_scaled)



theorem sharpened {g : Base} {T : Tilt} (h : Setup g T) {B : Panel} (hb : B.good)
    {l u : ℚ} {v : ℚ} (d : Dilation g T v) (hl₀ : 0 ≤ l) (hl : l < u) (i : Axis) {f : ℝ} (hf : f ∈ Ioc 0 1)
    {F : Table → ℝ} {P Q : ℝ} (hQ : 0 ≤ Q)
    (hF : ∀ x ∈ (panel T B (v*l) (v*u)).cut f, F x ≤ Cap.mid i x *
      max 0 (P-Q*(panel T B (v*l) (v*u)).param x)) :
    Major ((panel T B (v*l) (v*u)).cut f) F (((enlarged v (aligned g B l u)).cap i:ℝ)*Tiny.gain P Q f/2) := by
  rcases le_total (baseCap g B l u i) (allowance g B l u i) with ho | hn'
  · rw [factor_cap,cap_min,min_eq_left ho]
    exact Rise.layer h hb d hl₀ hl i hf hQ hF
  let Y := positionAt g B l (Fjord.stretch g*u)
  let r := Glint.ratios Y.f Y.z
  let q := Glint.tune Y.weights
  have hq : 0 < q := Glow.tune_pos _
  let w := (Glint.weight r q i.2.2 : ℝ)
  have hw : 0 ≤ w := Rat.cast_nonneg.mpr (Glow.weight_pos _ _ hq _).le
  let H := (billable B Y i.1:ℝ)
  have hn : 0 ≤ H := by unfold H; exact_mod_cast billable_nn B Y i.1
  by_cases hm : ((panel T B (v*l) (v*u)).cut 1).Nonempty
  · obtain ⟨y,hy⟩ := hm
    have he := projected h B l (Fjord.stretch g*u)
    refine panel_lift (mul_lt_mul_of_pos_left hl d.pos) i hf hQ hF (periodic (Glint.source r q i.2.2) (Glint.index r i.2.2))
      (periodic_cont ..) (Glow.nonnegative r q i.2.2) (mul_nonneg hn hw) ?_ ?_
    · intro x hx
      have hx' := larger d hl₀ hl hx
      have hz := sight h hb hx'.1.1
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
      exact mul_le_mul ((billed_ok h hb hx').2 i.1) (Glow.angular hR a z hq _) hs hn
    have hk : g.ik.interval.Holds T.k⁻¹ := he.ik.symm ▸ (sight h hb (larger d hl₀ hl hy).1.1).ik
    have h₀ := (calibrated hb).amount hk (Glint.source r q i.2.2) (Glint.index r i.2.2) (u-l)
    rw [Rat.cast_sub] at h₀
    have h₀' := fee_scaled (l := l) (u := u) d h₀
    rw [factor_cap,cap_min,min_eq_right hn',allowance,Rat.cast_mul v (billable B _ _ * _),Rat.cast_mul (billable B _ _),mul_assoc, mul_left_comm (v:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hn
    refine le_trans (mul_le_mul_of_nonneg_left h₀' hw) ?_
    have hc : (refined g B l u i.2.2 : ℝ) ≤ rat (Quick.up (refined g B l u i.2.2)) :=
      Rat.cast_le.mpr (Fleet.le_up _)
    nth_rw 1 [refined_eq] at hc
    rw [Rat.cast_mul] at hc
    rw [mul_left_comm w]
    exact mul_le_mul_of_nonneg_left hc (Rat.cast_nonneg.mpr d.pos.le)
  refine Major.widen (Major.none ?_) ?_
  · exact fun x hx => (hm ⟨x,Region.incl hf.2 hx⟩).elim
  exact div_nonneg (mul_nonneg (by rw [factor_cap]; exact_mod_cast mul_nonneg d.pos.le (aligned_nn g B l u i))
    (gain_nn hQ hf.1.le)) (by norm_num)

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
