import N18.Radial.ChartTinyPolar

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

abbrev Law := N18.Interpolation.LabelLaw.Shape

def vertical (a : Bool) : Direction := ⟨0,0,sign a,by simp [sign_sq]⟩

def ray (S : Law) (s a : Bool) (R : Frame) :=
  if s then S.first (vertical a) (capAxis R) else S.second (vertical a) (capAxis R)

def orient (s a : Bool) (R : Frame) :=
  let x := N18.dot (vertical a) (capAxis R)
  bit (if s then x else roots x)

theorem signed (S : Law) (s a : Bool) (R : Frame) :
    0 ≤ ray S s a R * sign (orient s a R) := by
  cases s
  · exact S.second_bound _ _
  exact (mul_nonneg S.nonneg (abs_nonneg _)).trans (S.first_bound _ _)

theorem compatible (S T : Law) (s a : Bool) (R : Frame) :
    0 ≤ ray S s a R * ray T s a R := by
  have h := mul_nonneg (signed S s a R) (signed T s a R)
  rwa [mul_mul_mul_comm,← sq,sign_sq,mul_one] at h

theorem axial_eq {c : ℝ} (hc : c ∈ Icc (0:ℝ) (7/100)) (a : Bool) :
    axial c 1 a = sign a := by
  have h : 0 < 1+sign a*c*1 := by
    cases a <;> simp [sign] <;> linarith only [hc.1,hc.2]
  rw [axial,div_eq_iff h.ne',mul_add,← mul_assoc,← mul_assoc (sign a) (sign a),
    ← sq,sign_sq]
  ring

theorem coord_eq {c : ℝ} (hc : c ∈ Icc (0:ℝ) (7/100)) (a : Bool) (R : Frame) :
    coord c 1 a (latitude R) (longitude R) = sign a * Hats.height R := by
  simp [coord,axial_eq hc,transverse,latitude_eq]

theorem channel_eq (S : Law) {c : ℝ} (hc : c ∈ Icc (0:ℝ) (7/100))
    (s a : Bool) (R : Frame) :
    channel S s c 1 a (latitude R) (longitude R) = ray S s a R := by
  simp only [channel,coord_eq hc,axial_eq hc,latitude_eq,ray,
    N18.Interpolation.LabelLaw.Shape.first,N18.Interpolation.LabelLaw.Shape.second,
    N18.dot,vertical,cap_height,Hats.height,zero_mul,zero_add]

theorem max_blend {x y r : ℝ} (hv : 0 ≤ x*y) (hr : r ∈ Icc (0:ℝ) 1) :
    max 0 (blend r x y) = blend r (max 0 x) (max 0 y) := by
  have h : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have v : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
    rcases lt_trichotomy x 0 with e|e|e
    · exact Or.inr ⟨e.le,le_of_not_gt fun t => hv.not_gt (mul_neg_of_neg_of_pos e t)⟩
    · rcases le_total 0 y with g|g
      · exact Or.inl ⟨e.ge,g⟩
      exact Or.inr ⟨e.le,g⟩
    exact Or.inl ⟨e.le,nonneg_of_mul_nonneg_right hv e⟩
  rcases v with ⟨a,b⟩|⟨a,b⟩
  · rw [max_eq_right a,max_eq_right b]
    exact max_eq_right (add_nonneg (mul_nonneg h a) (mul_nonneg hr.1 b))
  · rw [max_eq_left a,max_eq_left b,blend,blend,mul_zero,mul_zero,add_zero]
    exact max_eq_left (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h a)
      (mul_nonpos_of_nonneg_of_nonpos hr.1 b))

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
