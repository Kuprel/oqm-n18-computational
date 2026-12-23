import N18.Radial.ChartTinyArchRiseBase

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

open Floe (Dilation)
theorem northern {a b c D z₀ z₁ : ℚ} {v C z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 < v) (hc : v*c ≤ C)
    (hn : 0 ≤ z) (hz : z ∈ Icc (z₀:ℝ) z₁) (l u : ℚ) (y : ℝ) :
    v*beam (Fjord.north l u z₀ z₁ 1 c a b D) (y/v) ≤ ramps a b (C*z) y - D*(v*z) := by
  have h' : ((1:ℚ):ℝ)*c ≤ C/v := by
    rw [Rat.cast_one,one_mul]
    exact (le_div_iff₀' hv).mpr hc
  refine (mul_le_mul_of_nonneg_left
    (Floe.northern ha hb le_rfl le_rfl h' hn hz l u (y/v)) hv.le).trans ?_
  simp only [ramps,Rat.cast_one,one_mul,mul_sub,mul_add]
  rw [mul_left_comm v (a:ℝ),mul_left_comm v (b:ℝ),mul_max_of_nonneg _ _ hv.le,
    mul_max_of_nonneg _ _ hv.le,mul_zero,mul_add,mul_sub,mul_div_cancel₀ _ hv.ne',
    ← mul_assoc v (C/v),mul_div_cancel₀ _ hv.ne',mul_left_comm v (D:ℝ)]

open Berth

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p : Values}

theorem north_due (h : Setup g Q.T) {q : ℚ} (d : Dilation g Q.T q) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hp : Grounded p) (hl : 0 ≤ l) {x : Table}
    (hx : x ∈ (panel Q.T B l (Fjord.stretch g*u)).cut 1) :
    let P := positionAt g B l (Fjord.stretch g*u)
    let d := settle Native.table (meters g B l (Fjord.stretch g*u)) p (rat P.z.a)
    let L := Fjord.north l u (rat P.z.a) (rat P.z.b) 1 (basic g)
      (lead r g (directions B) l (Fjord.stretch g*u)) (follow r g (directions B) l (Fjord.stretch g*u)) d
    (q:ℝ)*beam L (B.ring.y Q.T x.1.1/q) ≤ Q.f x - q*bill mark (vector p) x := by
  have he := (north_iff B).mp hn
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hc : B.ring.C = .axis := by
    cases f : B.ring.C <;> simp [f,Circle.straight] at h₁ ⊢
  have hv := sight h hb hx.1.1
  have hv' := (projected h B l (Fjord.stretch g*u)).z
  have hy : 0 ≤ B.ring.y Q.T x.1.1 :=
    le_trans (Rat.cast_nonneg.mpr hl) hx.1.1.2.1.1
  have hq := full_price h k hx.1.2 hv hy
  rw [hc,h₂,Q.T.north_offset] at hq
  have hm := (billed_ok h hb hx).1
  rw [h₁,h₂] at hm
  have hz : Hats.height x.1.1 ∈
      Icc (rat (positionAt g B l (Fjord.stretch g*u)).z.a:ℝ) (rat (positionAt g B l (Fjord.stretch g*u)).z.b:ℝ) := by
    simp only [rat_eq]
    change (positionAt g B l (Fjord.stretch g*u)).z.interval.Holds _
    rw [positionAt,hv']
    exact hv.z
  have e : x = northTag x.1.1 :=
    (B.sector.tag_eq _ hx.1.1).trans (by change tag B.ring.C.straight B.ring.b _ = _; rw [h₁,h₂]; rfl)
  dsimp only
  refine le_trans (Rise.northern (toll_nn r g (directions B) l (Fjord.stretch g*u) (directions B).flag)
    (toll_nn r g (directions B) l (Fjord.stretch g*u) (!(directions B).flag)) (Rat.cast_pos.mpr d.pos) d.lower
    (show 0 ≤ Hats.height x.1.1 from abs_nonneg _) hz l u _) ?_
  rw [congrArg Q.f e,congrArg (bill mark (vector p)) e]
  refine sub_le_sub hq ?_
  rw [mul_left_comm _ (q:ℝ)]
  exact mul_le_mul_of_nonneg_left (settle_price hm hx.1.2 hp hz.1) (Rat.cast_nonneg.mpr d.pos.le)

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
