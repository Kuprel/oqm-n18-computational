import N18.Radial.ChartTinyAffine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

def tone (S : Law) (d : ℝ) (s b a : Bool) (R : Frame) :=
  sign b * ((1+sign a*d)*ray S s a R)

def demand (S : Law) (d : ℝ) (s b : Bool) (R : Frame) :=
  max 0 (tone S d s b true R) + max 0 (tone S d s b false R)

def firstLaw := (initial 1).shape

theorem tone_eq (S : Source) (d : ℚ) (s b a : Bool) (R : Frame) :
    tone S.law.shape d s b a R = targeted S d s b a (Hats.height R) := by
  rw [tone,targeted,← channel_eq S.law.shape (show (0:ℝ) ∈ Icc 0 (7/100) by norm_num)]
  rw [S.eqn]
  have hc : (0:ℝ) ∈ Icc 0 (7/100) := by norm_num
  simp only [channel,coord_eq hc,latitude_eq,axial_eq hc,Circle.response,Data.model]

theorem demand_le (S : Source) (d : ℚ) (s b a : Bool) (R : Frame) :
    targeted S d s b a (Hats.height R) ≤ demand S.law.shape d s b R := by
  rw [← tone_eq,demand]
  cases a
  · exact (le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))
  exact (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))

variable {d c : ℝ} (hc : c ∈ Icc (0:ℝ) d) (hd : d ∈ Ioc (0:ℝ) (7/100))

include hc hd

theorem raw_blend (T : Law) (s b a : Bool) (R : Frame) :
    max 0 (sign b * raw firstLaw T s d (c/d) c 1 a (latitude R) (longitude R)) =
      blend (c/d) (max 0 (tone firstLaw 0 s b a R)) (max 0 (tone T d s b a R)) := by
  have h : c ∈ Icc (0:ℝ) (7/100) := ⟨hc.1,hc.2.trans hd.2⟩
  have e : sign b * raw firstLaw T s d (c/d) c 1 a (latitude R) (longitude R) =
      blend (c/d) (tone firstLaw 0 s b a R) (tone T d s b a R) := by
    rw [raw,channel_eq _ h,channel_eq _ h]
    unfold tone blend
    ring
  rw [e]
  apply max_blend _ ⟨div_nonneg hc.1 hd.1.le,(div_le_one hd.1).mpr hc.2⟩
  have hv : 0 ≤ 1+sign a*d := by
    cases a <;> simp [sign] <;> linarith only [hd.1,hd.2]
  have k := mul_nonneg hv (compatible firstLaw T s a R)
  unfold tone
  rw [mul_mul_mul_comm,← sq,sign_sq]
  linarith only [k]

theorem surface_blend (T : Profile) (s b : Bool) (R : Frame) :
    surface T d c 1 s b (latitude R) (longitude R) =
      blend (c/d) (demand firstLaw 0 s b R) (demand T.shape d s b R) := by
  unfold surface density
  change max 0 (sign b * raw firstLaw _ _ _ _ _ _ _ _ _) +
    max 0 (sign b * raw firstLaw _ _ _ _ _ _ _ _ _) = _
  rw [raw_blend hc hd,raw_blend hc hd]
  unfold blend demand
  ring

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
