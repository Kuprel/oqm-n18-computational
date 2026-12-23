import N18.Radial.ChartTinySides

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


namespace Cell
variable (J : Cell) (B : Ring)

def block (G : Guide) (P Q : Slopes) : Block :=
  let α := scale (J.high B)
  let v := cache fun i => α * J.roof B i
  let a := J.amount B G P Q * G.discount
  ⟨⟨B.C.straight,B.b,J.l,J.u,v,v,a*J.l,a*J.u⟩,
    cache (Cap.crest B.C.straight B.b (J.low B) (J.high B))⟩

theorem good {Q : Scenario} {G : Guide} (h : G.Valid Q) (hs : strong Q)
    (hl : 0 ≤ J.l) (hu : J.l < J.u) :
    (J.block B G (Slopes.pack B.C Records.polar) (Slopes.pack B.C Q.P.data)).Good
      (strip Q.T B) (Q.residual debitRate) := by
  have ha : 0 < scale (J.high B) := by exact_mod_cast scale_pos (J.high B)
  refine ⟨hu,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [Edge.cap,block,cache_eq,max_self]
    exact mul_nonneg ha.le (canopy_nn ..)
  · exact mul_le_mul_of_nonneg_left hu.le (mul_nonneg (le_max_left _ _) (by exact_mod_cast h.2.1))
  · rintro p x ⟨R,rfl,hR,hy⟩
    have g : J.active B Q.T R := ⟨hy.1.le,hy.2.le⟩
    simp only [block,cache_eq]
    exact value_ok _ _ hR (J.heights B h.1 g).1 p
  · intro R hR t ht he
    change (strip Q.T B).y R = line J.l J.u t at he
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have hle : (J.l:ℝ) ≤ J.u := by exact_mod_cast hu.le
    have g : J.active B Q.T R := by
      rw [active,he]
      refine ⟨?_,line_bound ht' hle le_rfl⟩
      exact le_trans (le_of_eq (show (J.l:ℝ) = line J.l J.l t by unfold line; ring))
        (line_le ht' le_rfl hle)
    have hy : 0 ≤ (strip Q.T B).y R := (show (0:ℝ) ≤ J.l by exact_mod_cast hl).trans g.1
    refine le_trans (le_of_eq ?_) (J.residual B h hs hR g hy)
    rw [he]
    simp only [block,Rat.cast_mul,score]
    unfold line; ring
  intro i F P L hL hf
  have hn : 0 ≤ (J.roof B i.1 : ℝ) := by exact_mod_cast canopy_nn ..
  have hle : (J.l:ℝ) ≤ J.u := by exact_mod_cast hu.le
  simp only [Edge.cap,block,cache_eq,max_self]
  apply lift B.C.straight B.b (strip Q.T B) ⟨rfl,rfl⟩ i hle hn hL (allowance_nn (J.high B)) ?_
    (vertical Q.T.rot B.C.straight B.b i.1) (vertical_meas ..) (vertical_range _ _ _ _)
  · intro R hR
    exact J.roof_ok B h.1 hR.1 _
  · rintro x ⟨R,rfl,hR,hy⟩
    have g : J.active B Q.T R := ⟨hy.1.le,hy.2.le⟩
    exact ⟨R,⟨g,(rect_range _ _).2⟩,rfl,(hf R hR hy).trans
      (mul_le_mul_of_nonneg_right (J.shape_ok B h.1 hR g _) (le_max_left _ _))⟩
  rw [Rat.cast_mul]
  exact mul_le_mul_of_nonneg_right (scale_ge h.1 _ _) hn

end Cell

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
