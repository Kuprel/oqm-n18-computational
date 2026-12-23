import N18.Majority.Joint
import N18.Harmonic.Features

/-!
# Interpreting the grid in real arithmetic

A point may carry an arbitrary fraction of a cut. Two occurrences of
the same rounded cosine can have different fractions, for example at
the reflected longitudes of the two one-flip majorities.
-/
noncomputable section
namespace N18.Majority
open Harmonic (H V U M Ray wh wh_nn wh_scale h_pos u_pos floor_bound get_four SignPair
  sg phi unitCoord coord_real sum_four total total_add total_mul total_mul_left total_eq
  total_mono total_sum total_nonneg total_const shift)
open Harmonic.Fast

abbrev Vec := Place → ℝ

structure Pick where
  raw : Item
  x : ℝ
  y : ℝ
  part : ℝ

def Pick.f (p : Pick) := phi p.x p.y
def Pick.cost (p : Pick) := (p.raw.cost:ℝ)/H

structure Pick.Ok (p : Pick) : Prop where
  pos : 0 ≤ p.part
  le : p.part ≤ 1
  size : p.raw.cost ≤ 12*H
  node : p.raw.node = mkNode p.raw.node.ray
  valid : p.raw.node.ray.Valid
  xle : |p.x| ≤ 1
  yle : |p.y| ≤ 1
  dx : |p.x - p.raw.node.ray.X| ≤ 1/U
  dy : |p.y - p.raw.node.ray.Y| ≤ 1/U

structure Strip where
  z : Hat
  points : List Pick

def Strip.row (b : Strip) : Row := ⟨b.z,b.points.map Pick.raw⟩

structure Strip.Ok (b : Strip) : Prop where
  pos : 0 < b.points.length
  size : b.points.length < 2^64
  span : 0 < b.z.span
  good : ∀ p ∈ b.points, p.Ok

def Safe (g : List Strip) := ∀ b ∈ g, b.Ok

def Strip.scale (b : Strip) := b.z.weight / b.points.length
def Strip.avg (b : Strip) (f : Pick → ℝ) := total b.points f * b.scale
def Strip.feat (b : Strip) (p : Pick) (i : Place) := p.f i.2 * b.z.hat i.1

def expect (r : List Strip) (f : Strip → Pick → ℝ) := total r fun b => b.avg (f b)

def mass (r : List Strip) : Vec := fun i => expect r fun b p => b.feat p i
def outside (r : List Strip) : Vec := fun i => expect r fun b p => b.feat p i * p.part
def inside (r : List Strip) : Vec := mass r - outside r
def due (r : List Strip) := expect r fun _ p => p.cost*p.part
def shifted (s : Bool) (r : List Strip) := expect r fun _ p => (p.cost + shift s)*p.part

theorem lower_component {r : ℕ} (hr : r ≤ 2*U) {x : ℝ} (h : |x| ≤ 1)
    (e : |x-unitCoord r| ≤ 1/U) (s : Bool) :
    ((coord r s - 1:ℕ):ℝ) / U ≤ 1 + sg s*x := by
  have a : 0 ≤ 1 + sg s*x := by
    cases s <;> norm_num [sg] <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  by_cases h₁ : 1 ≤ coord r s
  · rw [Nat.cast_sub h₁,Nat.cast_one,sub_div,← coord_real hr]
    cases s <;> simp only [sg,Bool.false_eq_true,if_false,if_true]
    · linarith only [(abs_le.mp e).1]
    · linarith only [(abs_le.mp e).2]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div]
    exact a

theorem Pick.Ok.lower {p : Pick} (h : p.Ok) (i : SignPair) :
    wh (p.raw.node.pt.f.get i) ≤ p.f i := by
  have he := h.node
  conv_lhs => rw [he]
  simp only [mkNode,get_four,Pick.f,phi]
  refine (wh_scale _).trans ((div_le_div_of_nonneg_right
    (floor_bound _ (by decide : 0 < 4*U*U)) h_pos.le).trans ?_)
  have a := lower_component h.valid.1 h.xle h.dx i.1
  have b := lower_component h.valid.2 h.yle h.dy i.2
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mul_le_mul a b
    (by positivity) ((show (0:ℝ) ≤ _ by positivity).trans a)) (by norm_num : (0:ℝ) ≤ 4))
  push_cast
  rw [Harmonic.u_val,Harmonic.h_val]
  ring

theorem Pick.Ok.nn {p : Pick} (h : p.Ok) (i : SignPair) : 0 ≤ p.f i :=
  (wh_nn _).trans (h.lower i)

theorem Pick.unit (p : Pick) : ∑ s, p.f s = 1 := by
  rw [sum_four]
  norm_num [Pick.f,phi,sg]
  ring

theorem Hat.unit {z : Hat} (h : 0 < z.span) : ∑ i, z.hat i = 1 := by
  have hw := z.hat_eval (fun _ => 1)
  simp only [one_mul] at hw
  rw [hw,Hat.u,Hat.v,← add_div,← Nat.cast_add]
  exact div_self (Nat.cast_ne_zero.mpr h.ne')

theorem Strip.Ok.unit {b : Strip} (h : b.Ok) (p : Pick) : ∑ i, b.feat p i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Strip.feat,← Finset.sum_mul,p.unit,one_mul,Hat.unit h.span]

theorem Strip.scale_nn (b : Strip) : 0 ≤ b.scale :=
  div_nonneg b.z.weight_nn (Nat.cast_nonneg _)

theorem outside_nn {r : List Strip} (h : Safe r) (i : Place) : 0 ≤ outside r i :=
  total_nonneg r fun b hb => mul_nonneg (total_nonneg b.points fun p hp =>
    mul_nonneg (mul_nonneg ((h b hb).good p hp |>.nn _) (b.z.hat_nn _))
      ((h b hb).good p hp).pos) b.scale_nn

theorem shifted_south (r : List Strip) : shifted true r = due r := by
  simp [shifted,shift,due]

theorem shifted_north {r : List Strip} (h : Safe r) :
    shifted false r = due r + ∑ i, outside r i := by
  simp only [shifted,due,outside,expect,Strip.avg,shift,Bool.false_eq_true,
    ↓reduceIte,total_sum,← total_add]
  refine total_eq r fun b hb => ?_
  simp only [← Finset.sum_mul,total_sum,← add_mul,← total_add]
  congr 1
  refine total_eq b.points fun p _ => ?_
  rw [(h _ hb).unit]

end N18.Majority
