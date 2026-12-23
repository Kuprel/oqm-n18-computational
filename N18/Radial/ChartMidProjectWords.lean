import N18.Radial.ChartMidChannels
import N18.Radial.ChartMidAxisWords

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real MidCalc

namespace Site

def axisWords (w : Site) (a : Bool) : MidCalc.Axis :=
  ⟨w.axialI a,w.transI a,Cosine.tables (w.family a)⟩

def Tables (w : Site) := ∀ a, Cosine.Good (w.family a)

variable {w : Site} {z u v : ℤ} {x y : ℝ}

theorem project_near (hw : w.Valid) (a : Bool)
    (hz : Near z (sin x) 16) (hu : Near u (cos x) 16)
    (hv : Near v (cos y) 16) (hb : |real v| ≤ 1) :
    Near ((w.axisWords a).project z (product u v)) (coord w.c w.t a x y) 64 := by
  have z₀ := hz.bound (abs_sin_le_one x) (N:=2) (by norm_num [tick,MidCalc.unit])
  have h := hu.mul hv (abs_cos_le_one _) hb
  have h₀ : |cos x*cos y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)
  have p := h.bound h₀ (N:=2) (by norm_num [tick,MidCalc.unit])
  have e := (w.axial_near a).mul hz (axial_bound hw a) z₀
  have f := (trans_near hw a).mul h (trans_bound hw a) p
  have g := (e.add f).mono (show _ ≤ (64:ℝ) by norm_num)
  rw [← mul_assoc (transverse _ _ _)] at g
  exact g.clamp (coord_bound hw _ _ _)

theorem atPoint_near (hw : w.Valid) (he : w.Tables) (a s : Bool)
    (hz : Near z (sin x) 16) (hu : Near u (cos x) 16)
    (hv : Near v (cos y) 16) (hb : |real v| ≤ 1) :
    Near (((w.axisWords a).atPoint z (product u v)).get s) (w.offer s a x y) 69000 := by
  have h := project_near hw a hz hu hv hb
  let t := arccos (coord w.c w.t a x y)
  have cx := abs_le.mp (coord_bound hw a x y)
  have et : cos t = coord w.c w.t a x y := cos_arccos cx.1 cx.2
  rw [← et] at h
  have p := (he a).field_error h hz (abs_sin_le_one _) s
  rw [w.field_eq a s x y t et] at p
  cases s <;> exact p

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
