import N18.Radial.ChartTinyRidgeRate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (Cell strong)
variable (B : Ring) (J : Cell)

def charge (G : Guide) (a y : ℚ) :=
  if (B.C.straight,B.b) = (true,true) then
    let v := max (3/4) a
    v*y + (v-100*G.r)*G.floor*(if 103/100*G.r ≤ J.l then y-103/100*G.r else 0)
  else a*(G.discount*y)

def rate (G : Guide) (a y : ℝ) :=
  if (B.C.straight,B.b) = (true,true) then
    let v := max (3/4) a
    v*y + (v-100*G.r)*G.floor*(if 103/100*G.r ≤ J.l then y-103/100*G.r else 0)
  else a*(G.discount*y)

theorem charge_eq (G : Guide) (a t : ℝ) (b : ℚ) (hb : a = b) :
    line (charge B J G b J.l) (charge B J G b J.u) t =
      rate B J G a (line J.l J.u t) := by
  rw [hb]
  unfold charge rate
  split_ifs <;> push_cast <;> unfold line <;> ring

theorem charge_le {Q : Scenario} {G : Guide} (h : G.Valid Q)
    {a : ℚ} (ha : 0 ≤ a) (hu : J.l < J.u) : charge B J G a J.l ≤ charge B J G a J.u := by
  have hg : G.r ≤ 7/1000 := by
    have f : (G.r:ℝ) ≤ ((7/1000:ℚ):ℝ) := by simpa using h.1.1.2
    exact Rat.cast_le.mp f
  have hd : 0 ≤ G.discount := by exact_mod_cast h.2.1
  have hf : 0 ≤ G.floor := by exact_mod_cast h.2.2.2.2.1
  let v := max (3/4:ℚ) a
  have hv : 0 ≤ v - 100*G.r := by linarith only [hg,show 3/4 ≤ v from le_max_left _ _]
  unfold charge
  split
  · refine add_le_add (mul_le_mul_of_nonneg_left hu.le (ha.trans (le_max_right _ _))) ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hv hf)
    split
    · linarith only [hu]
    exact le_rfl
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.le hd) ha

theorem residual {Q : Scenario} {G : Guide} (h : G.Valid Q) (hs : strong Q)
    {R : Frame} (hR : Interior R) (g : active J B G.r Q.T R)
    (hy : 0 ≤ (strip G.r Q.T B).y R) :
    rate B J G (score B J G Q.P.data) ((strip G.r Q.T B).y R) ≤
      Q.residual (debitRate G.r) (tag B.C.straight B.b R) := by
  have hn : 0 ≤ (score B J G Q.P.data:ℝ) := by
    rw [score,amount,Rat.cast_max,Rat.cast_zero]
    exact le_max_left _ _
  have hraw := raw B J h hR g hy
  have e := (mul_le_mul_of_nonneg_left (lead B h hy) hn).trans hraw
  rw [rate,Scenario.residual,debit]
  by_cases ho : (B.C.straight,B.b) = (true,true)
  · obtain ⟨a,b⟩ := Prod.mk.inj ho
    have c : B.C = .axis := by cases m : B.C <;> simp [m,Circle.straight] at a ⊢
    have hx : B.y Q.T R = Q.T.xi R := by
      rw [← B.radius Q.T R
        (by rw [strip_eq] at hy; exact (shift_nn h.1.1.1 _ _).trans (sub_nonneg.mp hy)),
        c,Q.T.north_radius]
    have hy' : (strip G.r Q.T B).y R = Q.T.xi R :=
      by rw [strip_eq,hx,shift,if_pos ho,sub_zero]
    rw [if_pos ho,hy',a,b]
    rw [hx,a,b,c,Q.T.north_offset] at hraw
    let v := max (3/4:ℝ) (score B J G Q.P.data)
    have hf : v*(Q.T.xi R + Q.T.c * Hats.height R) ≤ Q.f (northTag R) := by
      unfold v
      rcases le_total (3/4:ℝ) (score B J G Q.P.data) with hq|hq
      · rw [max_eq_right hq]
        exact hraw
      rw [max_eq_left hq]
      exact hs hR
    have hu := mul_le_mul_of_nonneg_left (debit_north G.r R) Q.T.bias.1
    have hv : 0 ≤ v - 100*G.r := by
      linarith only [show 3/4 ≤ v from le_max_left _ _,h.1.1.2]
    have hh : (if 103/100*G.r ≤ J.l then Q.T.xi R-103/100*(G.r:ℝ) else 0) ≤
        Hats.height R := by
      split
      · linarith only [(abs_le.mp (h.1.height R)).1]
      exact abs_nonneg _
    have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh h.2.2.2.2.1) hv
    have hg := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h.2.2.2.2.2.1 (show 0 ≤ Hats.height R from abs_nonneg _)) hv
    unfold northTag at hu hf
    dsimp only
    change v*_+(v-100*(G.r:ℝ))*_*_ ≤ _
    linarith only [hu,hf,hw,hg]
  have hx : ¬ primary (tag B.C.straight B.b R) := ho
  rwa [if_neg ho,bill_partner (debit_other _) hx,mul_zero,sub_zero]

theorem nonneg {Q : Scenario} {G : Guide} (h : G.Valid Q) (hs : strong Q)
    {R : Frame} (hR : Interior R) (s b : Bool) :
    0 ≤ Q.residual (debitRate G.r) (tag s b R) := by
  rw [Scenario.residual,debit]
  by_cases he : (s,b) = (true,true)
  · obtain ⟨a,b'⟩ := Prod.mk.inj he
    rw [a,b']
    have hu := mul_le_mul_of_nonneg_left (debit_north G.r R) Q.T.bias.1
    have hf := hs hR
    have hh := mul_nonneg Q.T.bias.1 (show 0 ≤ Hats.height R from abs_nonneg _)
    unfold northTag at hu hf
    linarith only [hu,hf,(Q.T.xi_range R).1,mul_le_mul_of_nonneg_right h.1.1.2 hh,hh]
  rw [bill_partner (debit_other _) (show ¬ primary (tag s b R) from he),mul_zero,sub_zero]
  exact Q.nonneg _

end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
