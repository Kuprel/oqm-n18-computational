import N18.Radial.ChartMidTensorWords
import N18.Radial.ChartMidCorners

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

theorem blend_near {a b : ℤ} {x y k : ℝ} {r : ℚ}
    (h : Near a x k) (g : Near b y k) (hr : r ∈ Icc (0:ℚ) 1) :
    Near (Fixed.Circle.round ((1-r)*Fixed.Circle.val a+r*Fixed.Circle.val b))
      (blend r x y) (1+k) := by
  refine (MidCalc.rounded _).link ?_
  have hp : (r:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast hr.1,by exact_mod_cast hr.2⟩
  have hq := sub_nonneg.mpr hp.2
  push_cast
  rw [val_eq,val_eq,blend,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg hp.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h hq)
    (mul_le_mul_of_nonneg_left g hp.1)).trans_eq (by ring)

namespace Rule
variable {n : ℕ} {J : Rule n}

def position (J : Rule n) (i : Fin n) (s : Bool) : ℚ :=
  if s then (1+J.node i)/2 else (1-J.node i)/2

def compass (J : Rule n) (a b : ℤ) (i : Fin n) (s : Bool) :=
  let t := J.position i s
  circular (Fixed.Circle.round ((1-t)*Fixed.Circle.val a+t*Fixed.Circle.val b))

theorem placed (h : J.Valid) (i : Fin n) (s : Bool) :
    J.position i s ∈ Icc (0:ℚ) 1 := by
  have e := h.1 i
  unfold position
  split <;> constructor <;> linarith only [e.1,e.2]

theorem place_eq (J : Rule n) (x y : ℝ) (i : Fin n) (s : Bool) :
    blend (J.position i s) x y = J.point ((x+y)/2) ((y-x)/2) i s := by
  cases s <;> simp [position,point,blend] <;> ring

theorem aimed (hJ : J.Valid) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) π) (hy : y ∈ Icc (0:ℝ) π) (i : Fin n) (s : Bool) :
    J.point ((x+y)/2) ((y-x)/2) i s ∈ Icc (0:ℝ) π := by
  rw [← place_eq]
  have hp : (J.position i s : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast (placed hJ i s).1,by exact_mod_cast (placed hJ i s).2⟩
  exact ⟨blend_nonneg hp.1 hp.2 hx.1 hy.1,same_ceiling hp hx.2 hy.2⟩

theorem compass_ok (hJ : J.Valid) {a b : ℤ} {x y : ℝ}
    (ha : Near a x 13) (hb : Near b y 13)
    (hx : x ∈ Icc (0:ℝ) π) (hy : y ∈ Icc (0:ℝ) π) (i : Fin n) (s : Bool) :
    let t := J.point ((x+y)/2) ((y-x)/2) i s
    Near (J.compass a b i s).cos (cos t) 16 ∧
    Near (J.compass a b i s).sin (sin t) 16 := by
  have h := blend_near ha hb (placed hJ i s)
  rw [place_eq] at h
  have q := circular_ok h (aimed hJ hx hy i s) (by norm_num)
  norm_num at q
  exact q

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
