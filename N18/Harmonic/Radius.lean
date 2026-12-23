import N18.Harmonic.Plate

/-!
# Direction enclosures for the small-cut price tests
-/
noncomputable section
namespace N18.Harmonic.Shield

theorem max_toNat (n : ℤ) : (n.toNat:ℝ) = max (n:ℝ) 0 := by
  rw [← Int.cast_natCast,Int.ofNat_toNat,Int.cast_max,Int.cast_zero]

theorem upper_norm (d : Dir) :
    d.T^2 + d.B^2 ≤ ((normUp d:ℝ)/U)^2 := by
  have h : d.pt.t^2+d.pt.h^2 < normUp d ^ 2 := by
    rw [sq (normUp d)]
    exact Nat.lt_succ_sqrt _
  have hc : (d.pt.t:ℝ)^2+(d.pt.h:ℝ)^2 ≤ (normUp d:ℝ)^2 := by exact_mod_cast h.le
  rw [Dir.T,Dir.B,div_pow,div_pow,div_pow,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold Dir.x Dir.y
  split_ifs <;> simpa using hc

variable {t h c s : ℝ} {xs : List Dir} {a b : Law}

theorem norm_both (v : Through xs t h) (he : t^2+h^2=1) :
    v.r*U ≤ (max (normUp v.p) (normUp v.q) : ℕ) := by
  let R := max (normUp v.p) (normUp v.q)
  have bound (p : Dir) (hp : normUp p ≤ R) : p.T^2+p.B^2 ≤ ((R:ℝ)/U)^2 :=
    (upper_norm p).trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) u_pos.le) _)
  have hx := v.u.disk (bound v.p (le_max_left ..)) (bound v.q (le_max_right ..))
  rw [v.t_eq,v.h_eq,mul_pow,mul_pow,← mul_add,he,mul_one] at hx
  apply (le_div_iff₀ u_pos).mp
  exact le_of_sq_le_sq hx (by positivity)

theorem norm_lower {a : ℤ} {R n : ℕ} (hR : 0 < R)
    {r x : ℝ} (hx : 0 ≤ x) (ha : (a:ℝ)/U ≤ r*x) (hr : r*U ≤ (R:ℝ)) :
    ((a.toNat*n/R:ℕ):ℝ) ≤ n*x := by
  refine (floor_bound _ hR).trans ?_
  rw [Nat.cast_mul,div_le_iff₀ (Nat.cast_pos.mpr hR),max_toNat]
  have hd : max (a:ℝ) 0 ≤ (R:ℝ)*x := max_le
    (by linarith only [(div_le_iff₀ u_pos).mp ha,mul_le_mul_of_nonneg_right hr hx])
    (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)]

theorem norm_upper {a : ℤ} {r x : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r)
    (ha : r*x ≤ (a:ℝ)/U) : U*x ≤ (a.toNat:ℝ) := by
  rw [max_toNat]
  exact ((le_div_iff₀' u_pos).mp ((le_mul_of_one_le_left hx hr).trans ha)).trans (le_max_left ..)

structure Encloses (f : Frame) (c s t h : ℝ) : Prop where
  bias : (f.c:ℝ) ≤ H*c
  tlo : (f.t:ℝ) ≤ H*t
  thi : (H:ℝ)*t ≤ f.top
  lo : (f.small:ℝ) ≤ (U:ℝ)^2*(s*h)
  hi : (U:ℝ)^2*(s*h) ≤ f.big

theorem frame_ok (d : Between a b c s) (v : Through xs t h)
    (hp : v.p.next v.q = true) (hc : a.C ≤ c)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t^2+h^2=1) :
    Encloses (frame a b v.p v.q) c s t h := by
  simp only [Dir.next,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hx : v.p.T ≤ v.q.T := div_le_div_of_nonneg_right (Int.cast_le.mpr hp.1.1) u_pos.le
  have hy : v.q.B ≤ v.p.B := div_le_div_of_nonneg_right (Int.cast_le.mpr hp.1.2.1) u_pos.le
  have hv : 0 < max (normUp v.p) (normUp v.q) :=
    lt_of_lt_of_le (Nat.succ_pos _) (le_max_left ..)
  have hu := norm_both v he
  have tx := norm_lower (n:=H) hv ht ((v.u.lower le_rfl hx).trans_eq v.t_eq) hu
  have by' := norm_lower (n:=U) hv hh ((v.u.lower hy le_rfl).trans_eq v.h_eq) hu
  have tx' := norm_upper ht v.ge (v.t_eq.symm.le.trans (v.u.upper hx le_rfl))
  have by'' := norm_upper hh v.ge (v.h_eq.symm.le.trans (v.u.upper le_rfl hy))
  have hlo : (min a.sl b.sl:ℕ) ≤ (U:ℝ)*s := by
    rw [← div_le_iff₀' u_pos,← d.s_eq]
    apply d.u.lower
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) u_pos.le).trans d.left.1
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..)) u_pos.le).trans d.right.1
  have hhi : (U:ℝ)*s ≤ (max a.sh b.sh:ℕ) := by
    rw [← le_div_iff₀' u_pos,← d.s_eq]
    apply d.u.upper
    · exact d.left.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..)) u_pos.le)
    · exact d.right.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) u_pos.le)
  unfold frame
  refine ⟨?_,tx,?_,?_,?_⟩
  · unfold Law.C prob at hc
    norm_num [H,M] at hc ⊢
    linarith
  · norm_num [H,U] at tx' ⊢
    linarith only [tx']
  · dsimp only
    rw [Nat.cast_mul]
    exact (mul_le_mul hlo by' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hlo)).trans_eq
      (by ring)
  · dsimp only
    rw [Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul hhi by'' (by positivity) (Nat.cast_nonneg _))
    ring

#print axioms frame_ok
end N18.Harmonic.Shield
