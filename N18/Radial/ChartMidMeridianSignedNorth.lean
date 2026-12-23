import N18.Radial.ChartMidMeridianSignedPair

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Signed
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

variable {ws : List Lantern.Tariff}

theorem north {a : ℚ} {R : Frame} (hw : w ∈ ws) (ha : 0 ≤ a)
    (hl : (a:ℝ) ≤ 1+Phase.x R) (hu : (a:ℝ) ≤ 1-Phase.x R) (hi : Interior R) :
    bill mark (fun i => (w i:ℝ)) (northTag R) ≤
      bill mark (fun i => (rebate ws a i:ℝ)) (northTag R) := by
  simp only [bill,northTag,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (sign_le hw ha hl hu k j)
    (mul_nonneg (Arch.hat_nn true true R k) (Arch.Directed.shape_nn R j))
  simp only [Bound.mark_eq hi]
  norm_num [sign]
  linarith only [h]

def score (z : Balance.Cell) :=
  let y := z.info.band.P.y
  min (1 + rat y.a) (1 - rat y.b)

def factor (zs : List Balance.Cell) := max 0 (zs.foldr (fun z q => min (score z) q) 1)

theorem under {zs : List Balance.Cell} {z : Balance.Cell} (hz : z ∈ zs) :
    zs.foldr (fun u q => min (score u) q) 1 ≤ score z := by
  induction zs with
  | nil => simp at hz
  | cons a as ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hz with e|e
    · rw [e]; exact min_le_left ..
    exact min_le_of_right_le (ih e)

theorem discounted (h : Setup g Q.T) (hv : d.valid = true) (listed : w ∈ ws)
    {s : Route.State} (ok : Valid Q g r d w K A s)
    {x : Table} (hx : x ∈ Main.area Q w d.u (Tiny.quote K (masses A))) :
    bill mark (fun i => (w i:ℝ)) x ≤
      bill mark (fun i => (rebate ws (factor s.main) i:ℝ)) x := by
  obtain ⟨ps,eq,sub,cover⟩ := ok.2.1
  obtain ⟨z,hz,hp,_⟩ := cover x hx
  obtain ⟨hg,hn,_⟩ := plots ((Bool.and_eq_true _ _).mp hv).1 (sub hz)
  have jy : stamp g r z ∈ s.main := eq.symm ▸ List.mem_map_of_mem hz
  have bx := (pane_ok h hg hn hp).x
  have hy := under jy
  unfold score at hy
  let l := s.main.foldr (fun u q => min (score u) q) (1:ℚ)
  have hl : (l:ℝ) ≤ 1 + Phase.x x.1.1 := by
    have a := Rat.cast_le (K:=ℝ) |>.mpr (hy.trans (min_le_left _ _))
    rw [Rat.cast_add,Rat.cast_one] at a
    exact a.trans (add_le_add le_rfl bx.1)
  have hu : (l:ℝ) ≤ 1 - Phase.x x.1.1 := by
    have a := Rat.cast_le (K:=ℝ) |>.mpr (hy.trans (min_le_right _ _))
    rw [Rat.cast_sub,Rat.cast_one] at a
    exact a.trans (sub_le_sub_left bx.2 _)
  have H := north (R:=x.1.1) listed (show 0 ≤ factor s.main from le_max_left ..)
    (by rw [factor,Rat.cast_max,Rat.cast_zero]; exact max_le (by simpa [sign] using Bound.side_nn x.1.1 true) hl)
    (by rw [factor,Rat.cast_max,Rat.cast_zero]; exact max_le (by simpa [sign,sub_eq_add_neg] using Bound.side_nn x.1.1 false) hu)
    hx.1.2.1
  have e : x = northTag x.1.1 := by
    obtain ⟨j,k⟩ := Prod.mk.inj hx.1.1
    exact Prod.ext (Prod.ext rfl j) k
  simpa only [← e] using H

end Grid.Joint.Signed
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
