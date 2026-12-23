import N18.Radial.ChartRimNativeVerdict

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Cap Pole

def raised (u : ℚ) : ℚ :=
  ((scale u * 100000000).ceil:ℚ) / 100000000

theorem raised_ge (u : ℚ) : (scale u:ℝ) ≤ raised u := by
  exact_mod_cast (show scale u ≤ raised u by
    unfold raised
    apply (le_div_iff₀ (by norm_num : (0:ℚ) < 100000000)).mpr
    exact Rat.le_ceil)

theorem raised_pos (u : ℚ) : 0 < (raised u:ℝ) :=
  (scale_pos u).trans_le (raised_ge u)

theorem raised_ok {T : Tilt} (h : Near T) (B : Ring) (u : ℚ) :
    (strip T B).weight * (1+8*(allowance u:ℝ)) ≤ raised u :=
  (scale_ge h B u).trans (raised_ge u)

open Pole
namespace Cell
variable (J : Cell) (B : Ring)

def fastEdge (G : Guide) (P Q : Slopes) : Edge :=
  let α := raised (J.high B)
  let v := cache fun i => α * crest B.C.straight B.b (J.low B) (J.high B) i
  let a := α * J.floorRate B G (J.amount B G P Q)
  ⟨B.C.straight,B.b,J.l,J.u,v,v,a*J.l,a*J.u⟩

theorem fastGood {Q : Scenario} {G : Guide} (h : G.Valid Q) (hs : strong Q)
    (hl : 0 ≤ J.l) (hu : J.l < J.u) :
    Good (strip Q.T B) (Q.residual debitRate)
      (J.fastEdge B G (Slopes.pack B.C Records.polar) (Slopes.pack B.C Q.P.data)) := by
  have ha : 0 < raised (J.high B) := by exact_mod_cast raised_pos (J.high B)
  refine ⟨hu,?_,⟨rfl,rfl⟩,?_,?_⟩
  · intro i
    simp only [Edge.cap,fastEdge,cache_eq,max_self]
    exact mul_nonneg ha.le (crest_nn ..)
  · intro i
    refine ⟨crest B.C.straight B.b (J.low B) (J.high B) i.1,
      allowance (J.high B),by exact_mod_cast crest_nn ..,allowance_nn _,?_,?_⟩
    · simp only [Edge.cap,fastEdge,cache_eq,max_self,Rat.cast_mul]
      exact mul_le_mul_of_nonneg_right (raised_ok h.1 _ _) (by exact_mod_cast crest_nn ..)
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
  refine ⟨raised (J.high B),raised_pos _,?_,?_⟩
  · simp only [fastEdge,cache_eq]
    refine le_trans (crest_cost _ _ (J.heights B h.1 g).1 hp (raised_pos _)) (le_of_eq ?_)
    unfold line; ring
  have a := mul_le_mul_of_nonneg_left (J.residual B h hs hR g hy) (raised_pos (J.high B)).le
  refine le_trans (le_of_eq ?_) a
  rw [he]
  simp only [fastEdge,Rat.cast_mul,score]
  unfold line; ring

end Cell

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
