import N18.Radial.ChartFirstInlandHullScale

namespace N18.Radial.TinyNative.Delta.Quick.Hull

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem sum_cast (a z : Axis → ℚ) (x : ℚ) (hx : 0 ≤ x) (v : Values) (d : ℕ)
    (ha : common a axes ∣ d) (hz : common z axes ∣ d) (xs : List Axis)
    (h : ∀ i ∈ xs, i ∈ axes) (k : ℤ) :
    (((xs.filterMap (token d a z)).foldl (advance (fund v) x) k : ℤ) : ℚ) =
      k + (xs.map (unitPrice a z x v)).sum * (d*x.den*(fund v).d : ℕ) := by
  induction xs generalizing k with
  | nil => simp
  | cons i xs ih =>
    have hm := h i (List.mem_cons_self ..)
    have H := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    by_cases e : a i ≤ 0 ∧ 0 ≤ z i
    · have u : unitPrice a z x v i = 0 := by
        have hs := sub_nonpos.mpr (e.1.trans (mul_nonneg hx e.2))
        simp [unitPrice,max_eq_left hs]
      simpa only [List.filterMap_cons,token,if_pos e,List.map_cons,List.sum_cons,u,zero_add] using H k
    have hs := one_cast a z x v d i (dvd_trans (common_dvd hm) ha)
      (dvd_trans (common_dvd hm) hz) hm k
    simp only [List.filterMap_cons,token,if_neg e,List.foldl_cons,List.map_cons,List.sum_cons]
    rw [H,hs]
    ring

theorem prices_sum (t : Vec) (b : Bool) (a : Axis → ℚ) (v : Values) (x : ℚ) :
    sum (unitPrice a (fun i => tariff t b i.1) x v) + x*quota b =
    x*quota b + sum (fun i => if entry v i = 0 then 0
      else max 0 (a i - x*tariff t b i.1)*entry v i) := by
  rw [add_comm]
  congr 2
  ext i
  unfold unitPrice
  split
  · next h => rw [h,mul_zero]
  rfl

theorem dualPrice_eq (t : Vec) (b : Bool) (a : Axis → ℚ) (v : Values) (lam : ℚ) :
    dualPrice (fund v) b (sheet t b a) lam = dual t b v a lam := by
  let z := fun (i : Axis) => tariff t b i.1
  let x := max 0 lam
  let d := Nat.lcm (common a axes) (common z axes)
  have h := sum_cast a z x (le_max_left ..) v d (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    axes (fun _ hi => hi) 0
  have hd : 0 < d := Nat.lcm_pos (common_pos ..) (common_pos ..)
  have hu : 0 < (fund v).d := common_pos (entry v) axes
  have hy := x.den_pos
  have hn : ((d*x.den*(fund v).d : ℕ):ℚ) ≠ 0 := by positivity
  unfold dualPrice sheet dual
  dsimp only
  rw [h,Int.cast_zero,zero_add,mul_div_cancel_right₀ _ hn,axes_sum,add_comm,prices_sum]

end N18.Radial.TinyNative.Delta.Quick.Hull
