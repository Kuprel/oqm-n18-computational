import N18.Majority.Relabel

/-! # A cut estimate preserved by interpolation -/
noncomputable section
namespace N18.Majority
open Harmonic (Mix Tilt)

structure Control (δ a J W D : ℝ) : Prop where
  positive : 0 ≤ a
  small : δ * (J-W) ≤ a * (1-D-W)
  large : δ ≤ a → J ≤ 1-D

namespace Control
variable {δ a J J' W W' D D' : ℝ}

theorem avg (h : Control δ a J W D) (k : Control δ a J' W' D') (u : Mix) :
    Control δ a (u.avg J J') (u.avg W W') (u.avg D D') := by
  refine ⟨h.positive,?_,fun e => ?_⟩
  · have x := u.mono h.small k.small
    simp only [u.const_mul,u.sub,u.same] at x
    exact x
  · simpa only [u.sub,u.same] using u.mono (h.large e) (k.large e)

theorem close (h : Control δ a J W D) (hd : 0 < δ) {p : ℝ} (hp : W ≤ p) (hq : 1-D ≤ p) :
    J ≤ p := by
  rcases le_total δ a with ha|ha
  · exact (h.large ha).trans hq
  apply le_of_mul_le_mul_left _ hd
  linarith only [h.small,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hq h.positive]

end Control

theorem rows_total (v : Model) (x y : Vec) :
    ∑ i, rowHit v x y i*x i = main v x y := by
  simp only [rowHit,pairing,main,joint,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1 <;> apply Fintype.sum_congr <;> intro i <;>
    apply Fintype.sum_congr <;> intro j <;> ring

variable {p : Vertex} {g : Spec} {t : Tilt} {hs : Witness} {x y : List Strip}

theorem row_control (h : Matches p g t x y) (ok : accept p g t hs = true)
    (hv : blank p.law = true) (hz : ∀ i ∉ billed, mark hs.tag i = 0) (i : Place) :
    prob g.delta * (rowHit p.law (inside x) (inside y) i - mark hs.tag i) ≤
      rho i * (1 - (due x+due y) - pairing (mark hs.tag) (inside x)) := by
  by_cases k : i ∈ billed
  · have r : 0 < rho i := div_pos (Nat.cast_pos.mpr (in_billed k).2.2) (by norm_num [weightDen])
    have a := matches_prices h ok k
    have e : prob g.delta/rho i*rho i = prob g.delta := div_mul_cancel₀ _ r.ne'
    have b := mul_le_mul_of_nonneg_right a r.le
    simp only [add_mul,mul_right_comm (prob g.delta / rho i) _ (rho i),e] at b
    linarith only [b]
  · simp [unpaid_row hv k,hz i k,(unbilled k).2]

theorem control (h : Matches p g t x y) (ok : accept p g t hs = true)
    (hv : blank p.law = true) (hz : ∀ i ∉ billed, mark hs.tag i = 0)
    (e : main p.law (mass x) (mass y) = 1) (r : pairing rho (mass x) = 1) :
    Control (prob g.delta) (pairing rho (inside x))
      (main p.law (inside x) (inside y)) (pairing (mark hs.tag) (inside x)) (due x+due y) := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (rho_nn _) (inside_nn h.safeN i),?_,?_⟩
  · have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_right (row_control h ok hv hz i) (inside_nn h.safeN i)
    rw [← rows_total]
    generalize 1 - (due x+due y) - pairing (mark hs.tag) (inside x) = c at *
    simp only [pairing,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      mul_sub,sub_mul,← mul_assoc] at a ⊢
    refine a.trans_eq ?_
    exact Fintype.sum_congr _ _ fun i => mul_right_comm ..
  · intro k
    have f : pairing rho (inside x) = pairing rho (mass x) - pairing rho (outside x) := by
      simp only [pairing,inside,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    have z := large_bound h ok r (by linarith only [k,f,r])
    rw [remaining,e] at z
    linarith only [z]

#print axioms control
end N18.Majority
