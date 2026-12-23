import N18.Radial.ChartFirstInlandQuay
import N18.Radial.ChartTinyArchSweepEq

namespace N18.Radial.TinyNative.Delta.Quay
open Rank Sweep

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

theorem zero_cost {d : ℤ} (hd : 0 < d) : charge 0 d = 0 := by
  rw [charge,if_pos hd]
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem increasing {d : ℤ} (hd : 0 < d) : Monotone (fun r => charge r d) := by
  intro x y h
  simp only [charge,if_pos hd]
  exact Int.ediv_le_ediv hd (by omega)

theorem nonneg {d r : ℤ} (hd : 0 < d) (hr : 0 ≤ r) : 0 ≤ charge r d :=
  (zero_cost hd).symm.le.trans (increasing hd hr)

theorem fits {d x r : ℤ} (hd : 0 < d) : charge x d ≤ r ↔ x ≤ r*d := by
  rw [charge,if_pos hd,show (x+d-1)/d ≤ r ↔ (x+d-1)/d < r+1 by omega,
    Int.ediv_lt_iff_lt_mul hd,add_mul,one_mul]
  omega

theorem boundary (r : ℤ) {d : ℤ} (hd : 0 < d) : charge (r*d) d = r := by
  refine le_antisymm ((fits hd).mpr le_rfl) (le_of_not_gt fun h => ?_)
  have u := (fits (x:=r*d) (r:=r-1) hd).mp (by omega)
  rw [sub_mul,one_mul] at u
  omega

theorem budget_pos {l : ℤ} (hl : 0 < l) : 0 < scale^2*l^2 := by
  have h : 0 < scale := by decide
  positivity

theorem same {l : ℤ} (hl : 0 < l) (a b : ℤ) (ha : 0 ≤ a) :
    Rank.bound l l a b = charge (max 0 (b*l-a)) (scale^2*l^2) := by
  rw [Rank.bound,if_neg (not_lt.mpr ha)]
  by_cases hb : b ≤ 0
  · have q := mul_nonpos_of_nonpos_of_nonneg hb hl.le
    rw [if_pos hb,max_eq_left (sub_nonpos.mpr (q.trans ha)),zero_cost (budget_pos hl)]
  by_cases z : 2*a ≤ b*l
  · simp [hb,hl,z]
  have y := le_of_not_ge z
  simp [hb,hl,z,y]

theorem choose_cost {l r : ℤ} (hl : 0 < l) (hr : 0 ≤ r) (v : ℤ) (c : Control)
    (hc : 0 ≤ c.a) :
    charge (max r (high (v*l) c)) (scale^2*l^2) =
      max (charge r (scale^2*l^2)) (Rank.bound l l c.a (c.b*v)) := by
  rw [same hl _ _ hc,mul_assoc,← (increasing (budget_pos hl)).map_max]
  change charge _ _ = charge (max r (max 0 (high (v*l) c))) _
  rw [← max_assoc,max_eq_left hr]

end N18.Radial.TinyNative.Delta.Quay
