import N18.Radial.ChartLatitudeMeridianPeak

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch

namespace Grid


theorem panel_bound {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {z : Plot} {A : Set Table}
    (h : Setup g Q.T) (hb : z.b.good)
    (hn : (directions z.b).north = true) (a : ℚ)
    (ha : ∀ x ∈ A, x ∈ patch Q.T z ∧ z.b.ring.y Q.T x.1.1 ≤ (a:ℝ)) (i : Axis) :
    Major A (mark i) (bounded (make g r z) a i:ℝ) := by
  rw [bounded_eq,Rat.cast_max,Rat.cast_zero,Rat.cast_min,Rat.cast_mul]
  by_cases hx : A.Nonempty
  · refine Major.widen ?_ (le_max_right ..)
    rcases min_choice ((unitCost (make g r z) a i):ℝ)
        ((peak (make g r z).band.P i:ℝ) * (Dock.coverMass (make g r z) a:ℝ)) with e|e
    · rw [e]
      exact fixed_mean h hb hn a ha i
    rw [e]
    obtain ⟨x,hx⟩ := hx
    have hw : g.ik.interval.Holds Q.T.k⁻¹ :=
      (Arch.projected h z.b z.l z.u).ik.symm ▸ (sight h hb (ha x hx).1.1.1).ik
    have hw' : g.ik.interval.Holds (z.b.strip Q.T).k⁻¹ := hw
    have hc : Calibrated (directions z.b).a (z.b.strip Q.T).α (z.b.strip Q.T).β :=
      calibrated hb
    have hz : (z.l:ℝ) ≤ ((max z.l a:ℚ):ℝ) := Rat.cast_le.mpr (le_max_left ..)
    have hp : 0 ≤ (peak (make g r z).band.P i:ℝ) := peak_nn (pane_ok h hb hn (ha x hx).1) _
    refine Major.widen (Major.strip true true (z.b.strip Q.T) hz hp ?_)
      (mul_le_mul_of_nonneg_left ?_ hp)
    · intro y hy
      obtain ⟨hs,hm⟩ := ha y hy
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((north_iff z.b).mp hn)
      have et : y = tag true true y.1.1 :=
        (z.b.sector.tag_eq _ hs.1.1).trans
          (by change tag z.b.ring.C.straight z.b.ring.b _ = _;rw [h₁,h₂])
      refine ⟨y.1.1,⟨⟨hs.1.1.2.1.1,hm.trans (Rat.cast_le.mpr (le_max_right ..))⟩,
        hs.1.1.2.2⟩,et,?_⟩
      exact (congrArg (mark i) et).trans_le (peak_ok (pane_ok h hb hn hs) hs.1.2 i)
    rw [Dock.coverMass,Rat.cast_mul,Rat.cast_sub,mul_comm (z.b.strip Q.T).weight]
    exact mul_le_mul_of_nonneg_left (upper_weight hc hw') (sub_nonneg.mpr hz)
  exact Major.widen (Major.none (fun _ h₀ => (hx ⟨_,h₀⟩).elim)) (le_max_left ..)

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
