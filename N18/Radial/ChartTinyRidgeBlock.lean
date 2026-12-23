import N18.Radial.ChartTinyRidgeCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (Cell vertical vertical_range vertical_meas vertical_eq Block strong canopy canopy_ok canopy_nn value_ok lift)
variable (J : Cell) (B : Ring)

def roof (r : ℚ) := canopy B.C.straight B.b (deep J B r) (light J B r) (1001/1000*r)

theorem roof_ok {T : Tilt} {r : ℚ} (h : Range T r) {R : Frame} (g : active J B r T R) (i : KeyId) :
    let D := Wing.vertical T.rot B.C.straight B.b i
    D (rect T.rot R)+D ((rect T.rot R).1,1-(rect T.rot R).2) ≤ 2*(roof J B r i:ℝ) := by
  have hx := centres J B h g
  have h0 : 0 ≤ T.rot.h * (rect T.rot R).1 :=
    mul_nonneg (div_nonneg T.tilt.1 T.k_pos.le) (rect_range _ _).1.1
  have ht : |T.rot.w * side (rect T.rot R).1 (rect T.rot R).2| ≤
      ((1001/1000*r:ℚ):ℝ) := by
    rw [abs_mul,abs_of_nonneg h.axis.1]
    push_cast
    exact (mul_le_of_le_one_right h.axis.1 (Wing.Near.cosine _)).trans h.axis.2
  have e (x y : ℝ) : zCoord T.rot x (1-y) = T.rot.h*x - T.rot.w*side x y := by
    rw [zCoord,side,side,mul_sub,mul_one,Real.cos_pi_sub]
    ring
  dsimp only [Wing.vertical,roof]
  rw [e,zCoord]
  exact canopy_ok _ _ hx h0 ht i

theorem shape_ok {T : Tilt} {r : ℚ} (h : Range T r) {R : Frame} (hR : Interior R)
    (g : active J B r T R) (i : Axis) :
    Cap.mid i (tag B.C.straight B.b R) ≤
      Wing.vertical T.rot B.C.straight B.b i.1 (rect T.rot R) *
        (Cap.wave i (rect T.rot R).2 + allowance r (high J B r)) := by
  have hn := (vertical_range T.rot B.C.straight B.b i.1 (rect T.rot R)).1
  rw [Cap.mid_eq _ _ _ hR,← vertical_eq T.rot]
  have hv := heights J B h g
  exact mul_le_mul_of_nonneg_left (wave_bound h R i hv.1.2 hv.2) hn

def block (G : Guide) (P Q : Slopes) : Block :=
  let α := scale G.r (high J B G.r)
  let v := cache fun i => α * roof J B G.r i
  let a := amount J B G P Q
  ⟨⟨B.C.straight,B.b,J.l,J.u,v,v,charge B J G a J.l,charge B J G a J.u⟩,
    cache (Cap.crest B.C.straight B.b (low J B G.r) (high J B G.r))⟩

theorem good {Q : Scenario} {G : Guide} (h : G.Valid Q) (hs : strong Q)
    (hl : 0 ≤ J.l) (hu : J.l < J.u) :
    (block J B G (Slopes.pack B.C Records.polar) (Slopes.pack B.C Q.P.data)).Good
      (strip G.r Q.T B) (Q.residual (debitRate G.r)) := by
  have ha : 0 < scale G.r (high J B G.r) := by exact_mod_cast scale_pos h.1.1.1 (high J B G.r)
  refine ⟨hu,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [Edge.cap,block,cache_eq,max_self]
    exact mul_nonneg ha.le (canopy_nn ..)
  · exact charge_le B J h (le_max_left _ _) hu
  · rintro p x ⟨R,rfl,hR,hy⟩
    have g : active J B G.r Q.T R := ⟨hy.1.le,hy.2.le⟩
    simp only [block,cache_eq]
    exact value_ok _ _ hR (heights J B h.1 g).1 p
  · intro R hR t ht he
    change (strip G.r Q.T B).y R = line J.l J.u t at he
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have hle : (J.l:ℝ) ≤ J.u := by exact_mod_cast hu.le
    have g : active J B G.r Q.T R := by
      rw [active,he]
      refine ⟨?_,line_bound ht' hle le_rfl⟩
      exact le_trans (le_of_eq (show (J.l:ℝ) = line J.l J.l t by unfold line; ring))
        (line_le ht' le_rfl hle)
    have hy : 0 ≤ (strip G.r Q.T B).y R := (show (0:ℝ) ≤ J.l by exact_mod_cast hl).trans g.1
    refine le_trans (le_of_eq ?_) (residual B J h hs hR g hy)
    rw [he]
    exact charge_eq B J G _ _ _ rfl
  intro i F P L hL hf
  have hn : 0 ≤ (roof J B G.r i.1 : ℝ) := by exact_mod_cast canopy_nn ..
  have hle : (J.l:ℝ) ≤ J.u := by exact_mod_cast hu.le
  simp only [Edge.cap,block,cache_eq,max_self]
  apply lift B.C.straight B.b (strip G.r Q.T B) ⟨rfl,rfl⟩ i hle hn hL (allowance_nn h.1.1.1 (high J B G.r)) ?_
    (Wing.vertical Q.T.rot B.C.straight B.b i.1) (vertical_meas ..) (vertical_range _ _ _ _)
  · intro R hR
    exact roof_ok J B h.1 hR.1 _
  · rintro x ⟨R,rfl,hR,hy⟩
    have g : active J B G.r Q.T R := ⟨hy.1.le,hy.2.le⟩
    exact ⟨R,⟨g,(rect_range _ _).2⟩,rfl,(hf R hR hy).trans
      (mul_le_mul_of_nonneg_right (shape_ok J B h.1 hR g _) (le_max_left _ _))⟩
  rw [Rat.cast_mul]
  exact mul_le_mul_of_nonneg_right (scale_ge h.1 _ _) hn


end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
