import N18.Radial.ChartMidMeridianAsideValid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


open Shifted.Meter (decode)

variable {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
    {u v : Axis → ℝ} {p : Axis → ℚ}

def sheet (g : Base) (r : TinyNative.Delta.Rates) (B : Patch) :=
  Meter.fill (B.meanPanel g r)

def value (s : Meter.Grid) (i : Axis) : ℝ := Meter.decode (s.get i)

def domain (Q : Scenario) (v u : Axis → ℝ) (B : Patch) :=
  sublevel (B.slab.points Q.T) (Q.residual v) u

theorem one (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hv : ∀ i, Tiny.partner i → v i = 0)
    (hp : ∀ i, u i ≤ (p i:ℝ)) (s : Meter.Grid) (i : Axis) (B : Patch) (hg : B.Good) :
    Major (domain Q v u B) (mark i)
      (value (Meter.collect (Meter.series p) s (sheet g r B)) i - value s i) := by
  let P := Meter.series p
  have he (j : Axis) : u j ≤ (Details.values P j:ℝ) := by
    apply (hp j).trans
    rw [Details.values,show P = Meter.series p by rfl,Meter.series,Pole.Native.get_eq]
    exact Rat.cast_le.mpr (Arch.Fleet.le_up _)
  have a := Patch.improved h k hg hv (Details.values P) i
  apply (a.restrict (B:=domain Q v u B) (fun x hx => ⟨hx.1,hx.2.trans (bill_mono he x)⟩)).widen
  rw [le_sub_iff_add_le',value,value,sheet]
  rw [← Rat.cast_add]
  exact Rat.cast_le.mpr (Details.charge_patch g r P s i B hg)

theorem gone (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hv : ∀ i, Tiny.partner i → v i = 0)
    (hp : ∀ i, u i ≤ (p i:ℝ)) (s : Meter.Grid) (i : Axis) (B : Patch) (hg : B.Good)
    (hz : Meter.bucketWidth (Meter.series p) (sheet g r B) = 0) :
    Major (domain Q v u B) (mark i) 0 := by
  have a := one h k hv hp s i B hg
  simpa only [Meter.collect,hz,↓reduceIte,sub_self] using a

end Chart.Tiny.Focus.LatitudeBand.Grid.Side
end
end N18.Interpolation.LabelLaw.Ball
