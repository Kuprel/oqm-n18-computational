import N18.Harmonic.Radius

/-!
# Piecewise linear lower bounds on the true demand
-/
noncomputable section
namespace N18.Harmonic.Shield

variable {t h c s z y : ℝ} {l r : ℕ} {f : Frame}

theorem radii (hl : coord l ≤ z) (hr : z ≤ coord r) (hu : r ≤ U)
    (hy : 0 ≤ y) (he : z^2+y^2=1) :
    (radius r:ℝ) ≤ U*y ∧ U*y ≤ (radius l:ℝ)+1 := by
  have hz := (div_le_iff₀' u_pos).mp hl
  have hz' := (le_div_iff₀' u_pos).mp hr
  have h1 : (radius r)^2 + r^2 ≤ U^2 := by
    rw [radius,sq (Nat.sqrt _)]
    exact (Nat.add_le_add_right (Nat.sqrt_le _) _).trans_eq
      (Nat.sub_add_cancel (Nat.pow_le_pow_left hu _))
  have h2 : U^2 ≤ (radius l+1)^2 + l^2 := by
    have h := Nat.lt_succ_sqrt (U^2-l^2)
    rw [radius,sq (Nat.sqrt _ + 1)]
    exact Nat.sub_le_iff_le_add.mp h.le
  have q1 : (radius r:ℝ)^2 + (r:ℝ)^2 ≤ (U:ℝ)^2 := by exact_mod_cast h1
  have q2 : (U:ℝ)^2 ≤ ((radius l:ℝ)+1)^2 + (l:ℝ)^2 := by exact_mod_cast h2
  have he' := congrArg ((U:ℝ)^2*·) he
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [he',q1,pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hz) hz' 2]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [he',q2,pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2]

theorem ratio_bounds (hf : Encloses f c s t h) (hl : coord l ≤ z)
    (hr : z ≤ coord r) (hu : r ≤ U) (hp : 0 < r)
    (hy : 0 ≤ y) (he : z^2+y^2=1) :
    ((lines f l r).lo:ℝ)*z ≤ H*(s*h*y) ∧
      ((lines f l r).useHi = true → (H:ℝ)*(s*h*y) ≤ (lines f l r).hi*z) := by
  obtain ⟨hlo,hhi⟩ := radii hl hr hu hy he
  have hz := (div_le_iff₀' u_pos).mp hl
  have hz' := (le_div_iff₀' u_pos).mp hr
  have h₀ : (0:ℝ) ≤ (U:ℝ)^2*(s*h) := (Nat.cast_nonneg _).trans hf.lo
  have h₁ := mul_le_mul hf.lo hlo (Nat.cast_nonneg _) h₀
  have h₂ := mul_le_mul hf.hi hhi (by positivity) (Nat.cast_nonneg _)
  let v := H*f.small*radius r/(U*U*r)
  let w := H*f.big*(radius l+1)/(U*U*l) + 1
  have hu₀ : 0 < U := by decide
  have ha : 0 < U*U*r := by positivity
  have a : (v:ℝ)*(U*U*r:ℕ) ≤ ((H*f.small*radius r:ℕ):ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr ha)).mp
      (floor_bound (H*f.small*radius r) ha)
  push_cast at a
  constructor
  · change ((v:ℤ):ℝ)*z ≤ _
    rw [Int.cast_natCast]
    apply le_of_mul_le_mul_left _ (pow_pos u_pos 3)
    linarith only [a,mul_le_mul_of_nonneg_left h₁ h_pos.le,
      mul_le_mul_of_nonneg_left hz' (show 0 ≤ (v:ℝ)*U*U by positivity)]
  · intro ok
    have hd : 0 < l := of_decide_eq_true ok
    have hw := (between_floor (H*f.big*(radius l+1)) (show 0 < U*U*l by
      have : 0 < U := by decide
      positivity)).2
    have b : ((H*f.big*(radius l+1):ℕ):ℝ) ≤ (w:ℝ)*((U*U*l:ℕ):ℝ) := by
      rw [← div_le_iff₀ (Nat.cast_pos.mpr (show 0 < U*U*l by positivity))]
      rwa [show (w:ℝ) = ((H*f.big*(radius l+1)/(U*U*l):ℕ):ℝ)+1 by simp [w]]
    push_cast at b
    change _ ≤ (((w:ℤ):ℝ))*z
    rw [Int.cast_natCast]
    apply le_of_mul_le_mul_left _ (pow_pos u_pos 3)
    linarith only [b,mul_le_mul_of_nonneg_left h₂ h_pos.le,
      mul_le_mul_of_nonneg_left hz (show 0 ≤ (w:ℝ)*U*U by positivity)]

theorem limit_bound {a : Lines} (hz : 0 ≤ z)
    (hc : (a.c:ℝ) ≤ H*c) (ht : (a.t:ℝ) ≤ H*t) (ht' : (H:ℝ)*t ≤ a.top)
    (hl : (a.lo:ℝ)*z ≤ H*(s*h*y)) (hh : a.useHi = true → (H:ℝ)*(s*h*y) ≤ a.hi*z)
    (x : ℝ) :
    a.limit x*z ≤ H*quoteAt false (c*z) (t*z+s*h*y*x) := by
  let Z := quoteAt false (c*z) (t*z+s*h*y*x)
  have hi : (2*(a.c:ℝ))*z ≤ (H:ℝ)*Z := by
    have e : 2*(c*z) ≤ Z := by
      have e := le_max_left (c*z) |t*z+s*h*y*x|
      simp only [Z,quoteAt,sg,Bool.false_eq_true,↓reduceIte]
      linarith only [e]
    linarith only [mul_le_mul_of_nonneg_left e h_pos.le,mul_le_mul_of_nonneg_right hc hz]
  have left : c*z + (t*z+s*h*y*x) ≤ Z := by
    have e := (le_abs_self (t*z+s*h*y*x)).trans (le_max_right (c*z) _)
    simp only [Z,quoteAt,sg,Bool.false_eq_true,↓reduceIte]
    linarith only [e]
  have right : c*z - (t*z+s*h*y*x) ≤ Z := by
    have e := (neg_le_abs (t*z+s*h*y*x)).trans (le_max_right (c*z) _)
    simp only [Z,quoteAt,sg,Bool.false_eq_true,↓reduceIte]
    linarith only [e]
  have bz := mul_le_mul_of_nonneg_right hc hz
  have tz := mul_le_mul_of_nonneg_right ht hz
  have tz' := mul_le_mul_of_nonneg_right ht' hz
  change a.limit x*z ≤ (H:ℝ)*Z
  unfold Lines.limit
  split
  · rename_i hx
    rw [Lines.plus,max_mul_of_nonneg _ _ hz]
    apply max_le hi
    linarith only [bz,tz,mul_le_mul_of_nonneg_right hl hx,mul_le_mul_of_nonneg_left left h_pos.le]
  · rename_i hx
    have hn := (lt_of_not_ge hx).le
    rw [Lines.minus,max_mul_of_nonneg _ _ hz,max_mul_of_nonneg _ _ hz]
    refine max_le (max_le hi ?_) ?_
    · linarith only [bz,tz',mul_le_mul_of_nonpos_right hl hn,
        mul_le_mul_of_nonneg_left right h_pos.le]
    split
    · rename_i he
      unfold Lines.left
      linarith only [bz,tz,mul_le_mul_of_nonpos_right (hh he) hn,
        mul_le_mul_of_nonneg_left left h_pos.le]
    exact hi

theorem lines_ok (hf : Encloses f c s t h) (hl : coord l ≤ z)
    (hr : z ≤ coord r) (hu : r ≤ U) (hp : 0 < r)
    (hy : 0 ≤ y) (he : z^2+y^2=1) (x : ℝ) :
    (lines f l r).limit x*z ≤ H*quoteAt false (c*z) (t*z+s*h*y*x) := by
  obtain ⟨hlo,hhi⟩ := ratio_bounds hf hl hr hu hp hy he
  refine limit_bound ((show 0 ≤ coord l by unfold coord;positivity).trans hl) ?_ ?_ ?_ hlo hhi x
  · simpa only [lines,Int.cast_natCast] using hf.bias
  · simpa only [lines,Int.cast_natCast] using hf.tlo
  · simpa only [lines,Int.cast_natCast] using hf.thi

#print axioms lines_ok

end N18.Harmonic.Shield
