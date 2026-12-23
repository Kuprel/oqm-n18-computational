import N18.Majority.PriceSurface

/-! # Enclosing the radially normalized direction in a smaller box -/
noncomputable section
namespace N18.Majority.Fence

open Harmonic (Mix U M H u_pos m_pos h_pos floor_bound)
open Harmonic.Shield

theorem round_top (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ (( (a+(b-1))/b:ℕ):ℝ) := by
  apply (div_le_iff₀' (Nat.cast_pos.mpr hb)).mpr
  have hi : a ≤ b*((a+(b-1))/b) := by
    have := Nat.div_add_mod (a+(b-1)) b
    have := Nat.mod_lt (a+(b-1)) hb
    omega
  exact_mod_cast hi

theorem lin_cast (u : ℕ) (a b : ℤ) : (lin u a b:ℝ) = blend u a b := by
  unfold lin blend
  push_cast
  rfl

theorem mono_lin {a b : ℤ} {u : ℕ} {v : ℝ} (h : a ≤ b) (hu : (u:ℝ) ≤ v) :
    (lin u a b:ℝ) ≤ blend v a b := by
  rw [lin_cast]
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (Int.cast_le (R:=ℝ) |>.mpr h))]

theorem lin_mono {a b : ℤ} {u : ℕ} {v : ℝ} (h : a ≤ b) (hu : v ≤ u) :
    blend v a b ≤ (lin u a b:ℝ) := by
  rw [lin_cast]
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (Int.cast_le (R:=ℝ) |>.mpr h))]

theorem scaled_low {a : ℤ} {b N : ℕ} {t : ℝ} (hb : 0 < b)
    (ht : 0 ≤ t) (h : (a:ℝ) ≤ 64*b*t) :
    ((a.toNat*N/(64*b):ℕ):ℝ) ≤ N*t := by
  have d := Nat.mul_pos (by decide : 0 < 64) hb
  refine (floor_bound _ d).trans ((div_le_iff₀ (Nat.cast_pos.mpr d)).mpr ?_)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,max_toNat]
  have he := max_le h (show (0:ℝ) ≤ 64*b*t by positivity)
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq (by ring)

theorem scaled_high {a : ℤ} {b N : ℕ} {t : ℝ} (hb : 0 < b)
    (h : 64*(b:ℝ)*t ≤ a) :
    N*t ≤ (((a.toNat*N+(64*b-1))/(64*b):ℕ):ℝ) := by
  have d := Nat.mul_pos (by decide : 0 < 64) hb
  apply le_trans _ (round_top _ d)
  rw [le_div_iff₀ (Nat.cast_pos.mpr d),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,max_toNat]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (h.trans (le_max_left ..)) (Nat.cast_nonneg _))

structure Covers (e : EdgeData) (c s t h u v : ℝ) : Prop where
  bias : e.ca ≤ e.cb
  biasnn : 0 ≤ c
  reached : blend u e.ca e.cb = 64*M*c
  sl : (e.sl:ℝ) ≤ U*s
  sh : U*s ≤ e.sh
  ht : 0 ≤ t
  hh : 0 ≤ h
  monoT : e.p.x ≤ e.q.x
  monoH : e.q.y ≤ e.p.y
  rad : 0 < e.rad
  xt : 64*U*t ≤ blend v e.p.x e.q.x
  xt' : blend v e.p.x e.q.x ≤ 64*e.rad*t
  yh : 64*U*h ≤ blend v e.p.y e.q.y
  yh' : blend v e.p.y e.q.y ≤ 64*e.rad*h

variable {e : EdgeData} {d : Box} {c s t h u v : ℝ}

theorem down_lin {a b : ℤ} {u : ℕ} {v : ℝ} (h : b ≤ a) (hu : (u:ℝ) ≤ v) :
    blend v a b ≤ (lin u a b:ℝ) := by
  rw [lin_cast]
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (Int.cast_le (R:=ℝ) |>.mpr h))]

theorem lin_down {a b : ℤ} {u : ℕ} {v : ℝ} (h : b ≤ a) (hu : v ≤ u) :
    (lin u a b:ℝ) ≤ blend v a b := by
  rw [lin_cast]
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (Int.cast_le (R:=ℝ) |>.mpr h))]

theorem Covers.frame (g : Covers e c s t h u v) (ha : (d.a:ℝ) ≤ u)
    (hp : (d.p:ℝ) ≤ v) (hq : v ≤ d.q) :
    Encloses (e.frame d) c s t h := by
  have right := g.xt.trans (lin_mono g.monoT hq)
  have top := g.yh.trans (down_lin g.monoH hp)
  have left := (mono_lin g.monoT hp).trans g.xt'
  have bot := (lin_down g.monoH hq).trans g.yh'
  have lowh := scaled_low (N:=U) g.rad g.hh bot
  have mb := mono_lin (Int.ofNat_le.mpr g.bias) ha
  rw [Int.cast_natCast,Int.cast_natCast,g.reached] at mb
  unfold EdgeData.frame
  refine ⟨?_,scaled_low g.rad g.ht left,scaled_high (by decide : 0 < U) right,?_,?_⟩
  · refine (floor_bound _ (by decide : 0 < 64)).trans ?_
    rw [Nat.cast_mul,max_toNat]
    have h0 := max_le mb (show 0 ≤ 64*(M:ℝ)*c by have := g.biasnn;positivity)
    rw [Harmonic.m_val] at h0
    norm_num [H,M]
    linarith only [h0]
  · dsimp only
    rw [Nat.cast_mul]
    exact (mul_le_mul g.sl lowh (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans g.sl)).trans_eq
      (by ring)
  · dsimp only
    rw [Nat.cast_mul]
    have top' : (U:ℝ)*h ≤ ((((lin d.p e.p.y e.q.y).toNat+63)/64:ℕ):ℝ) := by
      refine le_trans ?_ (round_top _ (by decide : 0 < 64))
      rw [max_toNat,Nat.cast_ofNat,le_div_iff₀ (by norm_num)]
      exact le_trans (by linarith only [top]) (le_max_left ..)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul g.sh top' (mul_nonneg u_pos.le g.hh)
      (Nat.cast_nonneg _))

theorem Covers.reachable (g : Covers e c s t h u v)
    (hp : (d.p:ℝ) ≤ v) (hq : v ≤ d.q) :
    ¬ (lin d.q e.p.x e.q.x < 0 ∨ lin d.p e.p.y e.q.y < 0) := by
  have right := g.xt.trans (lin_mono g.monoT hq)
  have top := g.yh.trans (down_lin g.monoH hp)
  rw [not_or,not_lt,not_lt]
  have h₁ := (mul_nonneg (by positivity) g.ht).trans right
  have h₂ := (mul_nonneg (by positivity) g.hh).trans top
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

end N18.Majority.Fence
