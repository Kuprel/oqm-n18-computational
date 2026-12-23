import N18.Radial.ChartFirstInlandMarkDot

namespace N18.Radial.TinyNative.Delta.Quick.Mark

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem part_bound {m n s t r : ℤ} {u v : ℕ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : (u:ℤ)*sq ≤ s) (ht : (v:ℤ)*sq ≤ t) (hv : (v:ℤ) ≤ 100*radix) (hl : v ≤ u)
    (hr : width*r.toNat ≤ part u v m) :
    r ≤ upDiv (budget [(m,s),(n,t)]) cube := by
  let d := min width (m.toNat / step)
  have hd : d ≤ width := min_le_left _ _
  have hd' : (d:ℤ)*step ≤ m := by
    have e := (Nat.mul_le_mul_right step (min_le_right width (m.toNat / step))).trans
      (Nat.div_mul_le_self _ _)
    have f : (d:ℤ)*step ≤ (m.toNat:ℤ) := by exact_mod_cast e
    simpa only [Int.toNat_of_nonneg hm] using f
  have hp : (width:ℤ)*r ≤ ((width:ℤ)-d)*(v:ℤ)+(d:ℤ)*u := by
    have h : (width:ℤ)*(r.toNat:ℤ) ≤ (((width-d) * v+d*u:ℕ):ℤ) := by
      exact_mod_cast hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd] at h
    exact (mul_le_mul_of_nonneg_left (by omega : r ≤ (r.toNat:ℤ)) (by positivity)).trans h
  have hx : (d:ℤ)*step ≤ radix := by
    rw [factor]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  have hy : 0 ≤ sq := mul_nonneg radix_pos.le radix_pos.le
  have hz : 0 ≤ (d:ℤ)*step := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hvu : (v:ℤ) ≤ (u:ℤ) := by omega
  have hub : (v:ℤ)*sq ≤ s := (mul_le_mul_of_nonneg_right hvu hy).trans hs
  have e : r*cube ≤ (radix-(d:ℤ)*step)*((v:ℤ)*sq) + (d:ℤ)*step*((u:ℤ)*sq) := by
    calc
      _ = ((width:ℤ)*r)*((step:ℤ)*sq) := by rw [cube,factor]; ring
      _ ≤ (((width:ℤ)-d)*(v:ℤ)+(d:ℤ)*u)*((step:ℤ)*sq) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (by positivity) hy)
      _ = _ := by rw [factor]; ring
  apply Bounds.rounded_ge
  rw [Bounds.budget_pair]
  let a := min (min (100*cube) s) t
  have ha : (v:ℤ)*sq ≤ a := by
    refine le_min (le_min ?_ hub) ht
    exact (mul_le_mul_of_nonneg_right hv hy).trans_eq (by unfold cube; ring)
  have va : a ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have wa : a ≤ t := min_le_right _ _
  apply le_min
  · have h : s ≤ max (max 0 s) t := (le_max_right _ _).trans (le_max_left _ _)
    calc
      _ ≤ _ := e
      _ ≤ (radix-(d:ℤ)*step)*s + (d:ℤ)*step*s := add_le_add
        (mul_le_mul_of_nonneg_left hub (sub_nonneg.mpr hx)) (mul_le_mul_of_nonneg_left hs hz)
      _ = radix*s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h radix_pos.le
  · calc
      _ ≤ _ := e
      _ ≤ (radix-(d:ℤ)*step)*a + (d:ℤ)*step*s := add_le_add
        (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx)) (mul_le_mul_of_nonneg_left hs hz)
      _ = radix*a+((d:ℤ)*step*(s-a)+0) := by ring
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr va))
        (mul_nonneg hn (sub_nonneg.mpr wa)))

theorem flip_budget (m n s t : ℤ) :
    budget [(m,s),(n,t)] = budget [(n,t),(m,s)] := by
  rw [Bounds.budget_pair,Bounds.budget_pair]
  simp only [min_right_comm (100*cube) s t,max_right_comm (0:ℤ) s t]
  ring_nf

theorem paid_bound (p : Prices) (b : Clip) (i j : Key × ℤ)
    (hx : 0 ≤ b.k.x) (lx : b.k.x ≤ radix) (hm : 0 ≤ i.2) (hn : 0 ≤ j.2)
    (hi : 0 ≤ (Bounds.limits (p.get i.1)).lo) (hj : 0 ≤ (Bounds.limits (p.get j.1)).lo)
    (hp : paid p b i j = true) :
    b.u ≤ upDiv (budget [(i.2,price b.k.x b.k.y (p.get i.1)),
        (j.2,price b.k.x b.k.y (p.get j.1))]) cube := by
  let u := dot (first b.k.x) (last b.k.x) (p.get i.1)
  let v := dot (first b.k.x) (last b.k.x) (p.get j.1)
  have ht := dot_le hx lx b.k.y (p.get i.1) hi
  have hs := dot_le hx lx b.k.y (p.get j.1) hj
  have h : width*b.u.toNat ≤ blend u v i.2 j.2 := of_decide_eq_true hp
  rw [blend] at h
  split at h
  · next q => exact part_bound hm hn ht hs (dot_cap ..) q h
  · next q =>
    rw [flip_budget]
    exact part_bound hn hm hs ht (dot_cap ..) (le_of_not_ge q) h

end N18.Radial.TinyNative.Delta.Quick.Mark
