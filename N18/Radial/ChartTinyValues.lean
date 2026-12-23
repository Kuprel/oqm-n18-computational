import N18.Radial.ChartTinyGates

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

theorem top : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩

def origin := Source.read Records.polar_transforms Records.polar_fields

theorem initial_eq : firstLaw = origin.law.shape := by
  rw [firstLaw,initial,if_pos (by norm_num)]
  rfl

theorem inner_value {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)
    {R : Frame} (hR : Interior R) (s b : Bool) :
    required h hq (tilt 1 top) (tag s b R) =
      blend (interpolation p) (demand firstLaw 0 s b R)
        (demand Source.inner.law.shape (3/50) s b R) := by
  rw [tag,required_eq h top hR hq]
  have hc : bias p ∈ Icc (0:ℝ) (3/50) := by
    unfold bias; constructor <;> linarith only [h,hq]
  exact surface_blend hc (by norm_num) Source.inner.law s b R

theorem outer_value {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)
    {R : Frame} (hR : Interior R) (s b : Bool) :
    Bridge.needed h hq (tilt 1 top) (tag s b R) =
      blend (Bridge.t p) (demand firstLaw 0 s b R)
        (demand Source.outer.law.shape (7/100) s b R) := by
  rw [tag,needed_eq h top hR hq]
  have hc : bias p ∈ Icc (0:ℝ) (7/100) := by
    unfold bias; constructor <;> linarith only [h,hq]
  exact surface_blend hc (by norm_num) Source.outer.law s b R

def zeroDemand := required (p := 1/2) le_rfl (by norm_num) (tilt 1 top)
def highDemand := required (p := 53/100) (by norm_num) le_rfl (tilt 1 top)
def wideDemand := Bridge.needed (p := 107/200) (by norm_num) le_rfl (tilt 1 top)

theorem zero_value {R : Frame} (hR : Interior R) (s b : Bool) :
    zeroDemand (tag s b R) = demand firstLaw 0 s b R := by
  rw [zeroDemand,inner_value _ _ hR]
  norm_num [interpolation,blend]

theorem high_value {R : Frame} (hR : Interior R) (s b : Bool) :
    highDemand (tag s b R) = demand Source.inner.law.shape (3/50) s b R := by
  rw [highDemand,inner_value _ _ hR]
  norm_num [interpolation,blend]

theorem wide_value {R : Frame} (hR : Interior R) (s b : Bool) :
    wideDemand (tag s b R) = demand Source.outer.law.shape (7/100) s b R := by
  rw [wideDemand,outer_value _ _ hR]
  norm_num [Bridge.t,blend]

theorem zero_endpoint : Endpoint origin 0 zeroDemand := by
  refine ⟨fun _ => add_nonneg (le_max_left _ _) (le_max_left _ _),?_⟩
  intro R hR s b a
  rw [zero_value hR,initial_eq]
  simpa only [Rat.cast_zero] using demand_le origin 0 s b a R

theorem high_endpoint : Endpoint Source.inner (3/50) highDemand := by
  refine ⟨fun _ => add_nonneg (le_max_left _ _) (le_max_left _ _),?_⟩
  intro R hR s b a
  rw [high_value hR]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using demand_le Source.inner (3/50) s b a R

theorem wide_endpoint : Endpoint Source.outer (7/100) wideDemand := by
  refine ⟨fun _ => add_nonneg (le_max_left _ _) (le_max_left _ _),?_⟩
  intro R hR s b a
  rw [wide_value hR]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using demand_le Source.outer (7/100) s b a R

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
