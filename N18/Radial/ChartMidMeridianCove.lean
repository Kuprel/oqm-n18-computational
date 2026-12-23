import N18.Radial.ChartMidMeridianShorePack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Cove
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


variable {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
  {v u : Axis → ℝ} {zs : List Patch} {bs : List Meter.Bucket} {p : Axis → ℚ}

def Safe (Q : Scenario) (v u : Axis → ℝ) (zs : List Patch) : Prop :=
  ∀ (i : Axis) (x : ℝ), Major (unionOf Q v u zs) (mark i) x →
    Major (sublevel (remaining Q.T) (Q.residual v) u) (mark i) x

def Holds (Q : Scenario) (v u : Axis → ℝ) (g : Base) (r : TinyNative.Delta.Rates)
    (bs : List Meter.Bucket) : Prop :=
  ∃ zs, (∀ B ∈ zs, B.Good) ∧ Safe Q v u zs ∧ Valid u (zs.map (sheet g r)) bs

theorem step (h : Holds Q v u g r bs) (hp : ∀ i, u i ≤ (p i:ℝ)) :
    Holds Q v u g r (Aside.step bs p).2 := by
  obtain ⟨zs,hg,hs,hv⟩ := h
  exact ⟨zs,hg,hs,step_ok hv hp⟩

theorem beginWith {W : Walk} {U : Leg → ℚ}
    (h : Arch.Setup g Q.T) (hw : reached W U = true) (hu : Inside Q.T U) :
    Safe Q v u ((pieces W).filter (enabled · g)) := by
  intro i x m
  apply m.restrict
  intro y hy
  obtain ⟨B,hB,hy'⟩ := Patch.cover hw hu hy.1
  exact ⟨B,List.mem_filter.mpr ⟨hB,Patch.possible h (B.good hw hB) hy'⟩,hy',hy.2⟩

theorem paid (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hv : ∀ i, Tiny.partner i → v i = 0) (state : Holds Q v u g r bs)
    (hp : ∀ i, u i ≤ (p i:ℝ)) :
    Charges (sublevel (remaining Q.T) (Q.residual v) u)
        (fun i => ((Aside.step bs p).1.get i:ℝ)) := by
  obtain ⟨zs,hg,hc,hs⟩ := state
  intro i
  rw [total]
  let s := TinyNative.Index.mk Quick.empty Quick.empty
  have he : s.get i = 0 := by
    change TinyNative.Delta.entry (if i.2.1 then Quick.empty else Quick.empty) i = 0
    simp only [ite_self,Arch.Fleet.empty_cell]
  have m := folded h k hv hp zs hg hs s i
  have zz : value s i = 0 := by simp [value,he,Details.decode_zero]
  rw [zz,sub_zero] at m
  simp only [Meter.tally,Pole.Native.get_eq]
  exact hc i _ m

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Cove
end
end N18.Interpolation.LabelLaw.Ball
