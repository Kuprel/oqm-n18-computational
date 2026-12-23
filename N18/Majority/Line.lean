import N18.Majority.Invariant
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Uniform longitude and uniform height -/
noncomputable section
namespace N18.Majority

namespace Mean
variable {α β : Type} (m : Mean α)

def map (p : α → β) : Mean β where
  apply := {
    toFun := fun f => m (fun x => f (p x))
    map_add' := fun f g => m.add (fun x => f (p x)) (fun x => g (p x))
    map_smul' := fun c f => m.mul c (fun x => f (p x)) }
  norm := m.norm
  pos f h k := m.pos (fun x => f (p x)) (h.pre p) (fun _ => k _)

theorem map_eq (p : α → β) (f : β → ℝ) : m.map p f = m (fun x => f (p x)) := rfl

theorem congr {f g : α → ℝ} (h : ∀ x, f x = g x) : m f = m g :=
  congrArg m.apply (funext h)
end Mean

def longitude : Mean ℝ := uniform.toMean
def height : Mean ℝ := longitude.map Int.fract

theorem phase_shift {f : ℝ → ℝ} (hf : Limited f) (a : ℝ) :
    longitude (fun x => f (x+a)) = longitude f :=
  uniform.shift f hf a

theorem phase_reflect (f : ℝ → ℝ) : longitude (fun x => f (-x)) = longitude f :=
  uniform.reflect f

theorem height_eq (f : ℝ → ℝ) : height f = longitude (fun x => f (Int.fract x)) := rfl

theorem height_congr {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → x < 1 → f x = g x) :
    height f = height g :=
  longitude.congr fun x => h _ (Int.fract_nonneg x) (Int.fract_lt_one x)

theorem fract_bounded : Limited (Int.fract : ℝ → ℝ) :=
  Limited.range fun x => ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩

theorem fract_diff (x : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Int.fract (x-a) = Int.fract x-a + (if Int.fract x < a then 1 else 0) := by
  have h := Int.fract_nonneg x
  have k := Int.fract_lt_one x
  have e := Int.fract_add_floor x
  rw [Int.fract_eq_iff]
  split
  · exact ⟨by linarith,by linarith,⌊x⌋-1,by push_cast;linarith⟩
  · exact ⟨by linarith,by linarith,⌊x⌋,by linarith⟩

def below (a x : ℝ) : ℝ := if x < a then 1 else 0

theorem height_below {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : height (below a) = a := by
  have e := phase_shift fract_bounded (-a)
  simp only [← sub_eq_add_neg,fract_diff _ ha ha'] at e
  rw [longitude.add,longitude.sub,longitude.fixed] at e
  unfold height below
  rw [Mean.map_eq]
  linarith only [e]

theorem fract_reflection (x : ℝ) {a : ℝ} (ha : 0 < a) :
    0 ≤ 1-Int.fract x-Int.fract (-x) ∧ 1-Int.fract x-Int.fract (-x) ≤ below a (Int.fract x) := by
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h,h,below,if_pos ha]
    norm_num
  rw [Int.fract_neg h,sub_self]
  unfold below
  split <;> norm_num

theorem height_one : height (fun x => x) = 1/2 := by
  let F (x : ℝ) := 1-Int.fract x-Int.fract (-x)
  have hF : Limited F := ((Limited.const 1).sub fract_bounded).sub
    (fract_bounded.pre (fun x => -x))
  have nn := longitude.pos _ hF (fun x => (fract_reflection x zero_lt_one).1)
  have upper {a : ℝ} (ha : 0 < a) (hl : a ≤ 1) : longitude F ≤ a := by
    have hb : Limited (below a) := Limited.range (a:=0) (b:=1) fun t => by
      unfold below;split <;> norm_num
    exact le_trans (longitude.mono hF (hb.pre Int.fract) fun x =>
      (fract_reflection x ha).2) (height_below ha.le hl).le
  have e : longitude F = 0 := by
    refine le_antisymm ?_ nn
    by_contra! h
    have k := upper zero_lt_one le_rfl
    have t := upper (half_pos h) (by linarith)
    linarith
  unfold F at e
  rw [longitude.sub,longitude.sub,longitude.fixed,phase_reflect] at e
  rw [height_eq]
  linarith only [e]

#print axioms height_one
end N18.Majority
