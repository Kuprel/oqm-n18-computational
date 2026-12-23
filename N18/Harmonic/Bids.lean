import N18.Harmonic.Curve
import N18.Harmonic.Large

/-!
# Affine coefficients and their integer encodings
-/
noncomputable section
namespace N18.Harmonic
open Tiny

def mark (w : Offer) (i : Ix) : ℝ := (corner (w i.1) i.2 : ℝ)/H

def bid (l : Law) (δ : ℝ) (b : Ix → ℝ) (i : Ix) (s : Bool) (j : Ix) :=
  (if s then 0 else b j) + (δ/rho i)*l.full s i j

def fiber (v : Ix → ℝ) (k : K) (x y : ℝ) :=
  ∑ s, v (k,s) * phi x y s

theorem mark_fiber (w : Offer) (k : K) (x y : ℝ) :
    fiber (mark w) k x y = plane (w k) x y / H := by
  rw [fiber,sum_four]
  simp only [mark,corner,plane,phi,sg,Bool.false_eq_true,↓reduceIte]
  push_cast
  ring

theorem fiber_bid (l : Law) (δ : ℝ) (b : Ix → ℝ) (i : Ix)
    (s : Bool) (k : K) (x y : ℝ) :
    fiber (bid l δ b i s) k x y = (if s then 0 else fiber b k x y) +
      (δ/rho i) * fiber (l.full s i) k x y := by
  cases s <;> simp [fiber,bid,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem mat_sum (f : Law) (s : Bool) (i : Ix) (k : K) :
    (f.mat s i (k,true,true) : ℝ) =
      (f.mat s i (k,false,true):ℝ) + f.mat s i (k,true,false) - f.mat s i (k,false,false) := by
  rcases i with ⟨j,(_|_),(_|_)⟩ <;> simp [Law.mat] <;> ring

theorem fiber_full (l : Law) (i : Ix) (s : Bool) (k : K) (x y : ℝ) :
    fiber (l.full s i) k x y =
      (((l.mat s i (k,false,false) : ℝ) + l.mat s i (k,true,true)) +
       ((l.mat s i (k,false,false) : ℝ) - l.mat s i (k,true,false))*x +
       ((l.mat s i (k,false,false) : ℝ) - l.mat s i (k,false,true))*y)/(2*U) +
       if s then 0 else prob l.eps * rho i * rho (k,false,false) := by
  rw [fiber,sum_four]
  cases s <;> simp only [Law.full,Bool.false_eq_true,↓reduceIte,augmented,coeff,
     phi,sg,mat_sum,rho,reserve] <;> ring

theorem feature_pairing (v : Ix → ℝ) (z : Lat) (r : Ray) :
    pairing v (feature z r) = ∑ k, fiber v k r.X r.Y * z.hat k := by
  simp only [pairing,feature,feat,angular,Fintype.sum_prod_type,fiber,Finset.sum_mul,mul_assoc]

theorem denom_pos {i : Ix} (hi : 0 < reserve i) : 0 < (denominator i:ℝ) := by
  simp only [denominator,Int.cast_mul,Int.cast_natCast,m_val,q_val]
  positivity

theorem scale_bid {i : Ix} (hi : 0 < reserve i) (δ : ℕ) :
    (denominator i : ℝ)*H * (prob δ / rho i) = (δ:ℝ)*Q*Q*H := by
  have h : (reserve i : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hi)
  simp only [denominator,Int.cast_mul,Int.cast_natCast,prob,rho,m_val,q_val]
  field_simp

theorem terms_plane (l : Law) (δ : ℕ) (w : Offer) {i : Ix} (hi : 0 < reserve i)
    (s : Bool) (k : K) (x y : ℝ) :
    plane (terms l δ w i s k) x y =
      (denominator i:ℝ) * H * fiber (bid l (prob δ) (mark w) i s) k x y := by
  rw [fiber_bid,mark_fiber,fiber_full,mul_add,← mul_assoc _ (prob δ/rho i),scale_bid hi]
  cases s <;> simp only [plane,terms,Bool.false_eq_true,↓reduceIte,Int.cast_add,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero,Int.cast_ofNat]
  · simp only [prob,rho,h_val,m_val,q_val,u_val,denominator,Int.cast_mul,
      Int.cast_natCast]
    ring
  · rw [h_val,u_val]
    ring

end N18.Harmonic
