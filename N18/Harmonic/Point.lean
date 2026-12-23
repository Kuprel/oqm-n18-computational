import N18.Harmonic.Projection
import N18.Harmonic.Small

/-!
# Latitude and longitude features at a point
-/
noncomputable section
namespace N18.Harmonic
open Tiny

def atomAt (z x y : ℝ) (i : Ix) := phi x y i.2 * tent z i.1
def ax (m : Bool) (x : ℝ) := x / dil m
def ay (m : Bool) (x : ℝ) := if m then (2*x^2-1) / dil m else 0

theorem dil_pos (m : Bool) : 0 < dil m := lt_of_lt_of_le zero_lt_one (dil_lower m)

theorem point_pairing (v : Ix → ℝ) (z x y : ℝ) :
    pairing v (atomAt z x y) = ∑ k, fiber v k x y * tent z k := by
  simp only [pairing,atomAt,Fintype.sum_prod_type,fiber,Finset.sum_mul,mul_assoc]

theorem atomAt_linear {j : Segment} {a b : ℝ} (ha : atKnot j.castSucc ≤ a) (hb : b ≤ atKnot j.succ)
    (hab : a ≤ b) (u : Mix) (v : Ix → ℝ) (x y : ℝ) :
    pairing v (atomAt (u.avg a b) x y) =
    u.avg (pairing v (atomAt a x y)) (pairing v (atomAt b x y)) := by
  rw [point_pairing,point_pairing,point_pairing,u.sum]
  refine Fintype.sum_congr _ _ fun k => ?_
  rw [u.const_mul]
  exact congrArg (_ * ·) (tent_linear ha hb hab u.left u.right u.unit k)

theorem atomAt_grid {p : Lat} (hp : p.check = true) (r : Ray) :
    atomAt p.Z r.X r.Y = feature p r := by
  unfold atomAt feature feat angular
  rw [(Lat.normal_of hp).2]

theorem phi_bounds {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (i : SignPair) :
    0 ≤ phi x y i ∧ phi x y i ≤ 1 := by
  have h (s : Bool) (a : ℝ) (h : |a| ≤ 1) : 0 ≤ 1+sg s*a ∧ 1+sg s*a ≤ 2 := by
    obtain ⟨l,r⟩ := abs_le.mp h
    cases s <;> simp only [sg,Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith
  have l := h i.1 x hx
  have r := h i.2 y hy
  exact ⟨div_nonneg (mul_nonneg l.1 r.1) (by norm_num), (div_le_one (by norm_num : (0:ℝ)<4)).mpr
    ((mul_le_mul l.2 r.2 r.1 (by norm_num)).trans (by norm_num))⟩

theorem atomAt_bounds {z x y : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (i : Ix) :
    0 ≤ atomAt z x y i ∧ atomAt z x y i ≤ 1 := by
  obtain ⟨hu,he⟩ := tent_unit hz hz'
  have h := phi_bounds hx hy i.2
  have t : tent z i.1 ≤ 1 :=
    (Finset.single_le_sum (f:=tent z) (fun k _ => hu k) (Finset.mem_univ i.1)).trans_eq he
  exact ⟨mul_nonneg h.1 (hu i.1),mul_le_one₀ h.2 (hu _) t⟩

def coord (n : ℕ) : ℝ := (n:ℝ)/U

theorem coord_mono : StrictMono coord :=
  fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) u_pos

theorem coord_knot (i : K) : coord (knot i) = atKnot i := rfl

end N18.Harmonic
