import N18.Radial.ChartFirstInlandQuayBound

namespace N18.Radial.TinyNative.Delta.Quay
open Rank Sweep
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Column (seed_floor)

set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem lead_eq {l : ℤ} (hl : 0 < l) (v : ℤ) (xs : List Cluster) (r : ℤ) (hr : 0 ≤ r) :
    charge (lead (v*l) xs r) (scale^2*l^2) =
      Sweep.seed l l v xs (charge r (scale^2*l^2)) := by
  induction xs generalizing r with
  | nil => rfl
  | cons t ts ih =>
    rw [lead,Sweep.seed]
    cases t.body with
    | nil => exact ih r hr
    | cons c cs =>
      dsimp only
      by_cases hc : c.a < 0
      · have h : Rank.bound l l c.a (c.b*v) = -1 := by rw [Rank.bound,if_pos hc]
        have u := nonneg (budget_pos hl) hr
        rw [if_pos hc,h,max_eq_left (show -1 ≤ charge r (scale^2*l^2) by omega)]
        exact ih r hr
      rw [if_neg hc,ih _ (hr.trans (le_max_left ..)),choose_cost hl hr v c (le_of_not_gt hc)]

theorem scan_eq {l : ℤ} (hl : 0 < l) (v : ℤ) (xs : List Control) (r : ℤ) (hr : 0 ≤ r) :
    scan (v*l) (scale^2*l^2) xs r =
      Rank.maximum l l v xs (charge r (scale^2*l^2)) := by
  induction xs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    simp only [scan,Rank.maximum]
    by_cases hc : c.a < 0
    · have h : Rank.bound l l c.a (c.b*v) = -1 := by rw [Rank.bound,if_pos hc]
      rw [if_pos hc,h,if_neg (by decide : ¬(0:ℤ) ≤ -1)]
    have ha := le_of_not_gt hc
    have h : 0 ≤ Rank.bound l l c.a (c.b*v) := by
      rw [same hl _ _ ha]
      exact nonneg (budget_pos hl) (le_max_left ..)
    rw [if_neg hc,if_pos h,ih _ (hr.trans (le_max_left ..)),choose_cost hl hr v c ha,max_comm]

theorem skip_eq {l : ℤ} (hl : 0 < l) (v : ℤ) (c : Control) (r : ℤ) (hr : 0 ≤ r) :
    (decide (0 ≤ c.a) && decide (high (v*l) c ≤ r*(scale^2*l^2))) =
    (decide (0 ≤ Rank.bound l l c.a (c.b*v)) && decide (Rank.bound l l c.a (c.b*v) ≤ r)) := by
  by_cases hc : c.a < 0
  · have h : Rank.bound l l c.a (c.b*v) = -1 := by rw [Rank.bound,if_pos hc]
    simp [h,not_le.mpr hc]
  have ha := le_of_not_gt hc
  have hu := mul_nonneg hr (budget_pos hl).le
  have h := nonneg (budget_pos hl) (le_max_left 0 (c.b*(v*l)-c.a))
  simp only [ha,same hl _ _ ha,h,fits (budget_pos hl),max_le_iff,hu,true_and,
    high,mul_assoc]
  rfl

theorem walk_eq {l : ℤ} (hl : 0 < l) (v : ℤ) (xs : List Cluster) (r : ℤ) (hr : 0 ≤ r) :
    walk (v*l) (scale^2*l^2) xs r = Sweep.consume l l v xs r := by
  induction xs generalizing r with
  | nil => rfl
  | cons t ts ih =>
    have hs := scan_eq hl v t.body _ (mul_nonneg hr (budget_pos hl).le)
    rw [boundary r (budget_pos hl)] at hs
    simp only [walk,Sweep.consume,skip_eq hl v t.box r hr,hs]
    split
    · simp only [ih r hr]
    split
    · next z => exact ih _ z
    rfl

theorem amount_eq {l v : ℤ} (hl : 0 < l) (hv : 0 ≤ v) (cs : Series) :
    amount l v cs.schedule = Sweep.amount l l v cs 0 := by
  rw [amount,Sweep.amount,if_pos ⟨le_rfl,hv,fun _ => le_rfl⟩,
    lead_eq hl _ _ _ le_rfl,zero_cost (budget_pos hl)]
  exact walk_eq hl v _ _ (seed_floor ..)

end N18.Radial.TinyNative.Delta.Quay
