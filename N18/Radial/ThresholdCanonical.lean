import N18.Radial.ThresholdPlan
import N18.Radial.ThresholdFixed
import N18.Radial.ThresholdAlign

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

def tilt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Direction :=
  ⟨Real.sqrt (1-t^2),0,t,by
    rw [Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith [ht.1,ht.2])]
    ring⟩

structure Covariant (D : Direction → Table → ℝ) : Prop where
  meas : ∀ u, Measurable (D u)
  reverse : ∀ u, D (negAxis u) = D u
  transport : ∀ {u v L}, Align u v L → ∀ x, D v (liftFrame L x) = D u x

def Bound (f : Pair → ℝ) (d : Table → ℝ) :=
  ∀ A : Set Table, MeasurableSet A →
    (∫ x in A ×ˢ A, f x ∂reference) ≤ ∫ x in A, d x ∂tableLaw

theorem orient_bound {f : Pair → ℝ} (hf : Positive f) {D : Direction → Table → ℝ}
    (hD : Covariant D) {u v : Direction} {L : Frame} (a : Align u v L)
    (hfL : Invariant L f) (h : Bound f (D v)) :
    Bound f (D u) := by
  intro A hA
  let C := liftFrame (L⁻¹) ⁻¹' A
  have hc : MeasurableSet C := lift_meas _ hA
  have he : liftFrame L ⁻¹' C = A := by
    ext x
    simp [C,liftFrame]
  have hg : (∫ x in A, D u x ∂tableLaw) = ∫ x in C, D v x ∂tableLaw := by
    simpa only [he] using preimage_int (lift_law L) (hD.meas v) (hD.transport a) hc
  have hk : cross tableLaw (masked f) (liftFrame L ⁻¹' C) (liftFrame L ⁻¹' C) =
      cross tableLaw (masked f) C C :=
    preimage_int ((lift_law L).prod (lift_law L)) (masked_pos hf).meas
      (g := masked f) (fun x => hfL.mask x.1 x.2) (hc.prod hc)
  rw [he,cross_eq _ hA,cross_eq _ hc] at hk
  rw [hg,hk]
  exact h C hc

theorem canonical {f : Pair → ℝ} (hf : Positive f)
    (hs : ∀ L : Frame, Axial L → Invariant L f)
    {D : Direction → Table → ℝ} (hD : Covariant D)
    (h : ∀ t ht, Bound f (D (tilt t ht))) :
    ∀ u, Bound f (D u) := by
  have hp (u : Direction) (hz : 0 ≤ u.z) : Bound f (D u) := by
    have hu : u.z ∈ Icc (0:ℝ) 1 := ⟨hz,by nlinarith [u.unit,sq_nonneg u.x,sq_nonneg u.y]⟩
    obtain ⟨L,a⟩ := aim u (tilt u.z hu) rfl
    exact orient_bound hf hD a (hs L a.axial) (h u.z hu)
  intro u
  rcases le_total 0 u.z with h|h
  · exact hp u h
  · rw [← hD.reverse u]
    exact hp _ (neg_nonneg.mpr h)

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
