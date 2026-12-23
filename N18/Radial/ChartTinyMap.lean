import N18.Radial.ChartTinyBranch
import N18.Radial.ChartTinyAccept

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

namespace Cell
variable (J : Cell) (B : Ring)

theorem residual {Q : Scenario} {G : Guide} (h : G.Valid Q) (hs : strong Q)
    {R : Frame} (hR : Interior R) (g : J.active B Q.T R) (hy : 0 ≤ (strip Q.T B).y R) :
    J.score B G Q.P.data * (G.discount * (strip Q.T B).y R) ≤
      Q.residual debitRate (tag B.C.straight B.b R) := by
  have hn : 0 ≤ (J.score B G Q.P.data:ℝ) := by
    rw [score,amount,Rat.cast_max,Rat.cast_zero]
    exact le_max_left _ _
  have hraw := J.raw B h hR g hy
  have e := (mul_le_mul_of_nonneg_left (lead B h hy) hn).trans hraw
  by_cases ho : (B.C.straight,B.b) = (true,true)
  · obtain ⟨a,b⟩ := Prod.mk.inj ho
    have c : B.C = .axis := by
      cases m : B.C <;> simp [m,Circle.straight] at a ⊢
    have hx : B.y Q.T R = Q.T.xi R := by
      rw [← B.radius Q.T R (by rw [strip_eq] at hy; exact (shift_nn _ _).trans (sub_nonneg.mp hy)),
        c,Q.T.north_radius]
    have hy' : (strip Q.T B).y R = Q.T.xi R := by rw [strip_eq,hx,shift,if_pos ho,sub_zero]
    rw [hy',a,b]
    rw [hx,a,b,c,Q.T.north_offset] at hraw
    have hz := mul_nonneg Q.T.bias.1 (show 0 ≤ Hats.height R from abs_nonneg _)
    have hd : (G.discount:ℝ) ≤ 1 := h.2.2.1.trans (sub_le_self _ Q.T.bias.1)
    have hm := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Q.T.xi_range R).1 hd) hn
    have hu := mul_le_mul_of_nonneg_left (debit_north R) Q.T.bias.1
    have hf := hs hR
    unfold northTag at hu hf
    rw [Scenario.residual,debit]
    rcases le_total (1/3:ℝ) (J.score B G Q.P.data) with hq|hq
    · linarith only [hm,hraw,hu,mul_le_mul_of_nonneg_right hq hz]
    · linarith only [hm,hf,hu,mul_le_mul_of_nonneg_right hq (Q.T.xi_range R).1]
  have hx : ¬ primary (tag B.C.straight B.b R) := ho
  rwa [Scenario.residual,debit,bill_partner debit_other hx,mul_zero,sub_zero]

def edge (G : Guide) (P Q : Slopes) : Edge :=
  let α := scale (J.high B)
  let v := cache fun i => α * crest B.C.straight B.b (J.low B) (J.high B) i
  let a := α * J.amount B G P Q * G.discount
  ⟨B.C.straight,B.b,J.l,J.u,v,v,a*J.l,a*J.u⟩

theorem good {Q : Scenario} {G : Guide} (h : G.Valid Q) (hs : strong Q)
    (hl : 0 ≤ J.l) (hu : J.l < J.u) :
    Good (strip Q.T B) (Q.residual debitRate)
      (J.edge B G (Slopes.pack B.C Records.polar) (Slopes.pack B.C Q.P.data)) := by
  have ha : 0 < scale (J.high B) := by exact_mod_cast scale_pos (J.high B)
  refine ⟨hu,?_,⟨rfl,rfl⟩,?_,?_⟩
  · intro i
    simp only [Edge.cap,edge,cache_eq,max_self]
    exact mul_nonneg ha.le (crest_nn ..)
  · intro i
    refine ⟨crest B.C.straight B.b (J.low B) (J.high B) i.1,
      allowance (J.high B),by exact_mod_cast crest_nn ..,allowance_nn _,?_,?_⟩
    · simp only [Edge.cap,edge,cache_eq,max_self,Rat.cast_mul]
      exact mul_le_mul_of_nonneg_right (scale_ge h.1 _ _) (by exact_mod_cast crest_nn ..)
    intro R hR hr
    have g : J.active B Q.T R := ⟨hr.1.le,hr.2.le⟩
    obtain ⟨hz,hf⟩ := J.heights B h.1 g
    exact crest_shade h.1 _ _ hR hz hf i
  intro p hp R hR t ht he
  change (strip Q.T B).y R = line J.l J.u t at he
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hle : (J.l:ℝ) ≤ J.u := by exact_mod_cast hu.le
  have g : J.active B Q.T R := by
    rw [active,he]
    refine ⟨?_,line_bound ht' hle le_rfl⟩
    exact le_trans (le_of_eq (show (J.l:ℝ) = line J.l J.l t by unfold line; ring))
      (line_le ht' le_rfl hle)
  have hy : 0 ≤ (strip Q.T B).y R := (show (0:ℝ) ≤ J.l by exact_mod_cast hl).trans g.1
  refine ⟨scale (J.high B),scale_pos _,?_,?_⟩
  · simp only [edge,cache_eq]
    refine le_trans (crest_cost _ _ (J.heights B h.1 g).1 hp (scale_pos _)) (le_of_eq ?_)
    unfold line; ring
  have a := mul_le_mul_of_nonneg_left (J.residual B h hs hR g hy) (scale_pos (J.high B)).le
  refine le_trans (le_of_eq ?_) a
  rw [he]
  simp only [edge,Rat.cast_mul,score]
  unfold line; ring

end Cell

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
