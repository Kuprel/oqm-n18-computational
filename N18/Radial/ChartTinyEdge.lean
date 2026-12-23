import N18.Radial.ChartTinyLinear

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Phase Schur Mesh N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

def flat (p : Vector) (i : Axis) : ℝ := p i.1
def spread (m : Vector) (i : Axis) : ℝ := mean i.2 * (m i.1 : ℝ)

def cache {n : ℕ} {α : Type} (v : Fin n → α) : Fin n → α :=
  let a := Array.ofFn v
  fun i => a[i.val]'(by simp [a])

theorem cache_eq {n : ℕ} {α : Type} (v : Fin n → α) : cache v = v := by
  ext i
  simp [cache]

def dot (v p : Vector) : ℚ := ∑ i, v i * p i

theorem cast_dot (v p : Vector) :
    (dot v p : ℝ) = ∑ i, (v i:ℝ)*(p i:ℝ) := by simp [dot]

theorem interpolate {l u z : ℝ} (h : z ∈ Ioo l u) :
    ∃ t ∈ Ioo (0:ℝ) 1, z = line l u t := by
  have hu := sub_pos.mpr (h.1.trans h.2)
  refine ⟨(z-l)/(u-l),⟨div_pos (sub_pos.mpr h.1) hu,(div_lt_one hu).mpr
    (by linarith only [h.2])⟩,?_⟩
  unfold line
  field_simp
  ring

/-- One interval without any knot of a matching basis function. The
cost interpolated between its endpoints is a lower bound. -/
structure Edge where
  s : Bool
  b : Bool
  l : ℚ
  u : ℚ
  v : Vector
  w : Vector
  low : ℚ
  high : ℚ

namespace Edge
variable (e : Edge)

def region : Set Table := {x | ∃ R : Frame, x = tag e.s e.b R ∧
  Interior R ∧ Hats.height R ∈ Ioo (e.l:ℝ) e.u}

structure Good (d : Table → ℝ) : Prop where
  width : e.l < e.u
  shape : aligned e.s e.b e.l e.u = true
  left : e.v = height e.s e.b e.l
  right : e.w = height e.s e.b e.u
  start : 0 ≤ e.low
  finish : 0 ≤ e.high
  cost : ∀ R : Frame, Interior R → ∀ t ∈ Ioo (0:ℝ) 1,
    Hats.height R = line e.l e.u t → line e.low e.high t ≤ d (tag e.s e.b R)

def cap (i : KeyId) := max (e.v i) (e.w i)
def width := e.u-e.l

variable {e} {d : Table → ℝ} (h : e.Good d)

namespace Good
include h

theorem nn (i : KeyId) : 0 ≤ e.v i ∧ 0 ≤ e.w i := by
  rw [h.left,h.right]
  exact ⟨height_nn ..,height_nn ..⟩

theorem cap (i : KeyId) : 0 ≤ e.cap i := (h.nn i).1.trans (le_max_left _ _)

theorem mark_eq (R : Frame) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (he : Hats.height R = line e.l e.u t) (i : Axis) :
    mark i (tag e.s e.b R) = line (e.v i.1) (e.w i.1) t * slot R i.2 := by
  rw [h.left,h.right,← hat_line ⟨ht.1.le,ht.2.le⟩ h.width.le h.shape,← he]
  simp only [mark,feature,columnValue,tag,Bank.hat,Node.component,Node.weight,
    Key.node,Hats.height,ite_mul,zero_mul]

theorem bill_eq (R : Frame) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (he : Hats.height R = line e.l e.u t) (p : Vector) :
    bill mark (flat p) (tag e.s e.b R) = line (dot e.v p) (dot e.w p) t := by
  unfold bill
  rw [Fintype.sum_prod_type,cast_dot,cast_dot]
  simp only [h.mark_eq R ht he,flat,← Finset.sum_mul,← Finset.mul_sum,slot_one,mul_one]
  simp only [line,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]

theorem mark_le (R : Frame) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (he : Hats.height R = line e.l e.u t) (i : Axis) :
    mark i (tag e.s e.b R) ≤ (e.cap i.1 : ℝ) * slot R i.2 := by
  rw [h.mark_eq R ht he]
  exact mul_le_mul_of_nonneg_right (line_bound ⟨ht.1.le,ht.2.le⟩
    (by exact_mod_cast (le_max_left (e.v i.1) (e.w i.1)))
    (by exact_mod_cast (le_max_right (e.v i.1) (e.w i.1)))) (slot_nn _ _)

end Good
end Edge
end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
