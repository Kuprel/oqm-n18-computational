import N18.Harmonic.Bids

/-!
# Upper bounds for the grid maxima
-/
noncomputable section
namespace N18.Harmonic

def bill (b : Beam) (s : Bool) (v : Ix → ℝ) (z : Lat) (r : Ray) :=
  max (price s b r.X) (pairing v (feature z r))

namespace Tiny

def feeScale (i : Ix) : ℝ := (denominator i:ℝ)*H*L*(U:ℝ)^3

theorem feeScale_pos {i : Ix} (hi : 0 < reserve i) : 0 < feeScale i :=
  mul_pos (mul_pos (mul_pos (denom_pos hi) h_pos) (by norm_num [L])) (pow_pos u_pos _)

theorem scaled_price (i : Ix) (b : Beam) (s : Bool) (r : Ray) :
    feeScale i * price s b r.X = ((multiplier i * fixed b (X r) s : ℤ):ℝ) := by
  rw [Int.cast_mul,fixed_real]
  simp only [feeScale,multiplier,Int.cast_mul,Int.cast_natCast]
  ring

theorem upper_bid (q : Curve) (l : Law) (δ : ℕ) (w : Offer) {i : Ix}
    (hi : 0 < reserve i) (s : Bool) (z : Lat) {r : Ray} (hq : q.check r = true) :
    feeScale i * pairing (bid l (prob δ) (mark w) i s) (feature z r) ≤
      ((upper q (interp (terms l δ w i s) z)).eval (X r) : ℝ) := by
  refine le_trans (le_of_eq ?_) (bound_real q _ r hq)
  rw [feature_pairing,interp_real]
  simp only [terms_plane _ _ _ hi, mul_assoc,← Finset.mul_sum]
  unfold feeScale
  ring

theorem scaled_max (q : Curve) (l : Law) (δ : ℕ) (w : Offer) {i : Ix}
    (hi : 0 < reserve i) (s : Bool) (b : Beam) (z : Lat) {r : Ray} (hq : q.check r = true) :
    feeScale i * bill b s (bid l (prob δ) (mark w) i s) z r ≤
      (max (multiplier i*fixed b (X r) s)
        ((upper q (interp (terms l δ w i s) z)).eval (X r)) : ℤ) := by
  rw [bill,mul_max_of_nonneg _ _ (feeScale_pos hi).le,Int.cast_max,scaled_price]
  exact max_le_max le_rfl (upper_bid q _ _ _ hi _ _ hq)

theorem scaled_full (q : Curve) (l : Law) (δ : ℕ) (w : Offer) {i : Ix}
    (hi : 0 < reserve i) (b : Beam) (z : Lat) {r : Ray} (hq : q.check r = true) :
    feeScale i * (bill b false (bid l (prob δ) (mark w) i false) z r +
      bill b true (bid l (prob δ) (mark w) i true) z r) ≤
      (fullFee q (terms l δ w i false) (terms l δ w i true) (multiplier i) b z r : ℝ) := by
  rw [mul_add,fullFee,Int.cast_add]
  exact add_le_add (scaled_max _ _ _ _ hi _ _ _ hq) (scaled_max _ _ _ _ hi _ _ _ hq)

def rowScale (i : Ix) (n : ℕ) : ℝ := (2*U:ℝ)*n * feeScale i

theorem rowScale_pos {i : Ix} (hi : 0 < reserve i) {n : ℕ} (hn : 0 < n) : 0 < rowScale i n :=
  mul_pos (mul_pos (mul_pos (by norm_num) u_pos) (by exact_mod_cast hn)) (feeScale_pos hi)

theorem ceiling_real (δ : ℕ) (w : Offer) {i : Ix} (hi : 0 < reserve i) (n : ℕ) :
    (ceiling δ w i n:ℝ) =
      rowScale i n * (1 + (prob δ/rho i) * mark w i) := by
  have ha := scale_bid hi δ
  simp only [ceiling,Int.cast_mul,Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,
    rowScale,feeScale,mark]
  rw [h_val] at ha ⊢
  have e : (δ:ℝ)*Q*Q = (denominator i:ℝ)*(prob δ / rho i) := by linarith only [ha]
  rw [e]
  push_cast
  ring

theorem scale_expect (g : Grid) (i : Ix) {F : Lat → Ray → ℝ} {T : Lat → Ray → ℤ}
    (hn : 0 < g.lon.length) (h : ∀ z ∈ g.lat, ∀ r ∈ g.lon, feeScale i * F z r ≤ (T z r:ℝ)) :
    rowScale i g.lon.length * expect g F ≤
      (isum g.lat (fun z => isum g.lon (T z)*z.w) : ℝ) := by
  rw [rowScale, mul_assoc,← expect_mul,expect,← total_mul_left,isum_cast]
  apply total_mono
  intro z hz
  simp only [Int.cast_mul,isum_cast,Int.cast_natCast,Lat.weight]
  have hn' : (0:ℝ) < g.lon.length := by exact_mod_cast hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (total_mono _ (h z hz)) (Nat.cast_nonneg z.w))
  rw [u_val]
  field_simp

end Tiny
end N18.Harmonic
