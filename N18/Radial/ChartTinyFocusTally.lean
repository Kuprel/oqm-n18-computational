import N18.Radial.ChartTinyFocusAverage
import N18.Radial.ChartTinyFocusBook

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 550000

namespace Patch

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

variable {Q : Scenario} {r : TinyNative.Delta.Rates} {v : Axis → ℝ}

def meanPanel (B : Patch) (g : Base) (r : TinyNative.Delta.Rates) :=
  Shifted.prepare Pole.Native.table g r B.cell B.F.n

theorem mean_ok (h : Arch.Setup g T) (hg : B.Good) (i : Axis) (r : TinyNative.Delta.Rates) :
    Major (B.slab.points T) (mark i)
      (Shifted.mean (B.pane g) (B.meanPanel g r).full i:ℝ) := by
  let S := B.L.strip T B.slab.α B.slab.β B.slab.ord
  have hw : Fast.Word.one.interval.Holds S.k⁻¹ := by
    rw [Fast.Word.one_ok,show S.k = 1 from rfl,inv_one]
    exact one_ok
  have hs : ((B.F.u-B.F.l:ℚ):ℝ) = (B.F.u:ℝ)-B.F.l := Rat.cast_sub ..
  have hc : Arch.Calibrated B.band.a S.α S.β := Arch.calibrated hg.2.1
  refine major_mean B.L.ring.C.straight B.L.ring.b S (G := B.point g)
    (Rat.cast_le.mpr hg.2.2.2.le) hs.symm hw hc i ?_
  intro x hx
  refine ⟨x.1.1,?_,hx.1.1,hx.2.1,bound h hg hx,f_ok h hx,z_ok h hg hx⟩
  rw [Strip.band]
  have ey : S.y = B.L.y T := B.L.strip_y ..
  rw [ey]
  exact ⟨⟨hx.2.2.1.1.le,hx.2.2.1.2⟩,hx.2.2.2⟩

theorem improved (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hg : B.Good)
    (hv : ∀ i, Tiny.partner i → v i = 0) (p : Axis → ℚ) :
    Charges (sublevel (B.slab.points Q.T) (Q.residual v) (fun i => (p i:ℝ)))
      (fun i => (Shifted.improved (B.meanPanel g r) p i:ℝ)) := by
  intro i
  simp only [Shifted.improved,Rat.cast_min]
  rcases min_choice (((B.meanPanel g r).amount p i):ℝ)
      (Shifted.mean (B.meanPanel g r).pane (B.meanPanel g r).full i) with e|e
  · rw [e]
    exact charges h k hg hv p i
  rw [e]
  exact (mean_ok h hg i r).restrict fun _ hx => hx.1

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
