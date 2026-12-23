import N18.Radial.ChartMidMeridianPactPayment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open Pact
open Quick

variable {g g₁ : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
  {u v : Axis → ℝ} {p p₀ : Axis → ℚ} {zs : List Patch}

def Safe (Q : Scenario) (v u : Axis → ℝ) (zs : List Patch) : Prop :=
  ∀ (f : Axis → ℚ) (x : ℝ), Major (unionOf Q v u zs) (bill mark (fun j => (f j:ℝ))) x →
    Major (sublevel (remaining Q.T) (Q.residual v) u) (bill mark (fun j => (f j:ℝ))) x

theorem skipped (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hv : ∀ i, Tiny.partner i → v i = 0)
    (hp : ∀ i, u i ≤ (p i:ℝ)) (hg : ∀ B ∈ zs, B.Good) (f : Axis → ℚ) :
    Major (unionOf Q v u (zs.filter fun B => !(Cove.choose g r p B)))
      (bill mark (fun j => (f j:ℝ))) 0 := by
  induction zs with
  | nil => simpa [unionOf] using (Major.empty (F:=bill mark (fun j => (f j:ℝ))))
  | cons B bs ih =>
    have ht := ih (fun D hd => hg D (List.mem_cons_of_mem _ hd))
    rw [List.filter_cons]
    split
    · next he =>
      have hz : Meter.bucketWidth (Meter.series p) (sheet g r B) = 0 := by
        simpa [Cove.choose,Side.charged] using he
      have a := charged h k hv hp f B (hg B (List.mem_cons_self ..))
      simp only [expense,Coupon.width_eq,piece,hz,mul_zero,Details.decode_zero,Rat.cast_zero] at a
      have e : unionOf Q v u (B :: (bs.filter fun B => !(Cove.choose g r p B))) =
          domain Q v u B ∪ unionOf Q v u (bs.filter fun B => !(Cove.choose g r p B)) := by
        ext x
        simp [unionOf,or_and_right,exists_or]
      rw [e]
      simpa using a.union ht
    exact ht

theorem trim {W : Walk} {U : Leg → ℚ}
    (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hw : reached W U = true) (hu : Inside Q.T U) (hv : ∀ i, Tiny.partner i → v i = 0)
    (hp : ∀ i, u i ≤ (p i:ℝ)) :
    Safe Q v u (Cove.active g r p W) := by
  intro f x m
  have hg : ∀ B ∈ (pieces W).filter (enabled · g), B.Good :=
    fun B hB => B.good hw (List.mem_filter.mp hB).1
  have a := skipped h k hv hp hg f
  have b := a.union m
  rw [zero_add] at b
  apply b.restrict
  intro y hy
  obtain ⟨B,hB,hy'⟩ := Patch.cover hw hu hy.1
  have hB' : B ∈ (pieces W).filter (enabled · g) := List.mem_filter.mpr ⟨hB,Patch.possible h (B.good hw hB) hy'⟩
  by_cases hc : Cove.choose g r p B = true
  · exact Or.inr ⟨B,List.mem_filter.mpr ⟨hB',hc⟩,hy',hy.2⟩
  exact Or.inl ⟨B,List.mem_filter.mpr ⟨hB',by simpa using hc⟩,hy',hy.2⟩

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
end
end N18.Interpolation.LabelLaw.Ball
