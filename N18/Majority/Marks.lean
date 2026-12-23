import N18.Majority.Currency
/-!
# Comparing the offer density and the stored price coefficients
-/
noncomputable section
namespace N18.Majority
open Harmonic (H U M h_pos u_pos sg phi sum_four SignPair)

def mark (w : Quote) (i : Place) : ℝ := ((w i.1).corner i.2:ℝ)/H
def fiber (v : Vec) (j : Pos) (x y : ℝ) := ∑ s, v (j,s) * phi x y s

theorem mark_fiber (w : Quote) (k : Pos) (x y : ℝ) :
    fiber (mark w) k x y = plane (w k) x y / H := by
  rw [fiber,sum_four]
  simp only [mark,Coeff.corner,plane,phi,sg,Bool.false_eq_true,↓reduceIte]
  push_cast
  ring

theorem feat_pair (v : Vec) (b : Strip) (p : Pick) :
    pairing v (b.feat p) = b.z.atPoint (fun k => fiber v k p.x p.y) := by
  unfold Hat.atPoint
  rw [← show ∑ k, fiber v k p.x p.y * b.z.hat k = _ from b.z.hat_eval _]
  simp only [pairing,Strip.feat,Pick.f,Fintype.sum_prod_type,fiber,Finset.sum_mul,mul_assoc]

theorem mark_bound (w : Quote) {b : Strip} {p : Pick} (hz : 0 < b.z.span) (hp : p.Ok) :
    pairing (mark w) (b.feat p) ≤ ((interp b.z w).val p.raw.node.ray:ℝ)/U/H := by
  rw [feat_pair]
  simp only [mark_fiber]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (interp_upper hz w hp) h_pos.le)
  unfold Hat.atPoint
  ring

def rateK (δ : ℕ) (i : Place) : ℝ :=
  (δ:ℝ)*100*weightDen/(M*reserveN i)

def scaleK (δ : ℕ) (i : Place) (x : ℤ) := up (x*δ*100*weightDen) (M*reserveN i)

def mainTerms (m : Model) (s : Bool) (i : Place) (k : Pos) : Coeff :=
  let u := m.entry s i.1 k
  let q := (u.a:ℤ)-u.b
  ⟨(u.a:ℤ)+u.b+u.d,if i.2.1 then -q else q,if i.2.2 then u.d else -(u.d:ℤ)⟩

theorem mainTerms_corner (m : Model) (s : Bool) (i j : Place) :
    (mainTerms m s i j.1).corner j.2 = (m.mat s i j:ℤ) := by
  rcases i with ⟨i,(_|_),(_|_)⟩
  all_goals rcases j with ⟨j,(_|_),(_|_)⟩ <;> simp [mainTerms,Coeff.corner,Model.mat] <;> omega

theorem scaleK_bound (δ : ℕ) {i : Place} (hi : 0 < reserveN i) (x : ℤ) :
    rateK δ i*x ≤ (scaleK δ i x:ℝ) ∧ (scaleK δ i x:ℝ) ≤ rateK δ i*x+1 := by
  have w := up_int (x*δ*100*weightDen) (Nat.mul_pos (by decide : 0 < M) hi)
  unfold scaleK rateK
  push_cast at w
  rw [show (x:ℝ)*δ*100*weightDen/((M:ℝ)*reserveN i) =
    (δ:ℝ)*100*weightDen/((M:ℝ)*reserveN i)*x by ring] at w
  exact w

def bump (s : Bool) (m : Model) (δ : ℕ) (k : Pos) : ℤ :=
  if s then 0 else up ((δ:ℤ)*m.reserve*reserveN (k,false,false)) weightDen

theorem scale_corner (δ : ℕ) {i : Place} (hi : 0 < reserveN i) (s : SignPair)
    (z : Coeff) (e : ℤ) :
    rateK δ i * (z.corner s:ℝ) + e ≤
      ((Coeff.mk (scaleK δ i z.a+2+e) (scaleK δ i z.b) (scaleK δ i z.c)).corner s:ℝ) := by
  have h := scaleK_bound δ hi
  rcases s with ⟨(_|_),(_|_)⟩ <;>
    simp only [Coeff.corner,Bool.false_eq_true,↓reduceIte] <;> push_cast <;>
    linarith only [(h z.a).1,(h z.b).1,(h z.b).2,(h z.c).1,(h z.c).2]

theorem ker_bound (m : Model) (s : Bool) (δ : ℕ) {i : Place} (hi : 0 < reserveN i)
    (j : Place) :
    (prob δ / rho i)*m.full s i j ≤ mark (ker s m δ i) j := by
  have v := scale_corner δ hi j.2 (mainTerms m s i j.1) (bump s m δ j.1)
  rw [mainTerms_corner,Int.cast_natCast] at v
  refine le_trans ?_ (div_le_div_of_nonneg_right v h_pos.le)
  have hr : 0 < (reserveN i:ℝ) := by exact_mod_cast hi
  have eq :
      (prob δ/rho i)*coeff (m.mat s) i j =
      rateK δ i * (m.mat s i j:ℝ) / H := by
    unfold prob rho coeff rateK
    norm_num only [Harmonic.u_val,Harmonic.h_val,Harmonic.m_val,weightDen,Nat.cast_ofNat]
    field_simp
    ring
  cases s
  · have ex := (up_int ((δ:ℤ)*m.reserve*reserveN (j.1,false,false)) (by decide : 0 < weightDen)).1
    rw [Model.full,if_neg (by decide),augmented,mul_add,add_div,eq]
    refine add_le_add le_rfl (le_trans ?_ (div_le_div_of_nonneg_right ex h_pos.le))
    push_cast
    have rr : reserveN (j.1,false,false) = reserveN j := rfl
    rw [rr]
    unfold prob rho
    norm_num only [Harmonic.h_val,Harmonic.m_val,weightDen,Nat.cast_ofNat]
    field_simp
    exact le_of_eq (by ring)
  · simpa only [Model.full,↓reduceIte,bump,Int.cast_zero,add_zero] using eq.le

theorem Model.full_nn (m : Model) (s : Bool) (i j : Place) : 0 ≤ m.full s i j := by
  cases s
  · exact augmented_nn m zero_le_one i j
  · exact coeff_nn _ _ _

def charge (m : Model) (s : Bool) (δ : ℕ) (i : Place) : Vec :=
  fun j => prob δ / rho i * m.full s i j

theorem charge_bounds (m : Model) (s : Bool) (δ : ℕ) {i : Place} (hi : 0 < reserveN i)
    {b : Strip} {p : Pick} (hz : 0 < b.z.span) (hp : p.Ok) :
    0 ≤ pairing (charge m s δ i) (b.feat p) ∧
    pairing (charge m s δ i) (b.feat p) ≤
      ((interp b.z (ker s m δ i)).val p.raw.node.ray:ℝ)/U/H := by
  have h (j : Place) : 0 ≤ b.feat p j := mul_nonneg (hp.nn _) (b.z.hat_nn _)
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg
    (div_nonneg (prob_nn _) (rho_nn _)) (m.full_nn ..)) (h j)),?_⟩
  refine le_trans ?_ (mark_bound _ hz hp)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ker_bound m s δ hi j) (h j)

end N18.Majority
