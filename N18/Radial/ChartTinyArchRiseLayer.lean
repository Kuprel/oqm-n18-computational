import N18.Radial.ChartTinyArchRiseMass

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

theorem layer {g : Base} {T : Tilt} (h : Setup g T) {B : Panel} (hb : B.good)
    {l u : ℚ} {v : ℚ} (d : Dilation g T v) (hl₀ : 0 ≤ l) (hl : l < u) (i : Axis) {f : ℝ} (hf : f ∈ Ioc 0 1)
    {F : Table → ℝ} {P Q : ℝ} (hQ : 0 ≤ Q)
    (hF : ∀ x ∈ (panel T B (v*l) (v*u)).cut f, F x ≤ Cap.mid i x *
      max 0 (P-Q*(panel T B (v*l) (v*u)).param x)) :
    Major ((panel T B (v*l) (v*u)).cut f) F (((v*baseCap g B l u i:ℚ):ℝ)*Tiny.gain P Q f/2) := by
  let Y := positionAt g B l (Fjord.stretch g*u)
  let r := ratios Y.f Y.z
  let H := (billable B Y i.1:ℝ)
  have hn : 0 ≤ H := by unfold H; exact_mod_cast billable_nn B Y i.1
  by_cases hm : ((panel T B (v*l) (v*u)).cut 1).Nonempty
  · obtain ⟨y,hy⟩ := hm
    have he := projected h B l (Fjord.stretch g*u)
    let E := Y.mask Native.table g (directions B) 0 (u-l)
    have eq : E.cap i = baseCap g B l u i := by
      unfold E
      rw [Position.mask,Native.stash_eq,sub_zero,Envelope.cap,make]
      rw [show Envelope.height (TinyNative.Delta.collect (Y.roof Native.table (directions B))) i.1 = billable B Y i.1 from collected (billable_nn B Y) _]
      rfl
    rw [← eq,← factor_cap]
    refine panel_lift (e := enlarged v E) (mul_lt_mul_of_pos_left hl d.pos) i hf hQ hF (periodic r i.2.2)
      (periodic_cont ..) (periodic_nn (bounds_ok ..) _) hn ?_ ?_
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
      exact mul_le_mul ((billed_ok h hb hx').2 i.1) (angular hR a z _) hs hn
    have hk : g.ik.interval.Holds T.k⁻¹ := he.ik.symm ▸ (sight h hb (larger d hl₀ hl hy).1.1).ik
    rw [factor_cap,eq,baseCap,Rat.cast_mul v (billable B _ _ * _),Rat.cast_mul (billable B _ _),mul_left_comm (v:ℝ)]
    have h₀ := (calibrated hb).amount hk r i.2.2 (u-l)
    rw [Rat.cast_sub] at h₀
    have h₀' := fee_scaled (l := l) (u := u) d h₀
    exact mul_le_mul_of_nonneg_left h₀' hn
  refine Major.widen (Major.none ?_) ?_
  · exact fun x hx => (hm ⟨x,Region.incl hf.2 hx⟩).elim
  exact div_nonneg (mul_nonneg (by exact_mod_cast mul_nonneg d.pos.le (base_nn g B l u i))
    (gain_nn hQ hf.1.le)) (by norm_num)

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
