import N18.Radial.ChartMidMeridianCove

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Cove
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


variable {g g₁ : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
  {v u : Axis → ℝ} {zs : List Patch} {p : Axis → ℚ}

def choose (g : Base) (r : TinyNative.Delta.Rates) (p : Axis → ℚ) (B : Patch) :=
  charged (Meter.series p) (sheet g r B)

theorem cut (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hv : ∀ i, Tiny.partner i → v i = 0)
    (hp : ∀ i, u i ≤ (p i:ℝ)) (hg : ∀ B ∈ zs, B.Good) (i : Axis) :
    Major (unionOf Q v u (zs.filter fun B => !(choose g r p B))) (mark i) 0 := by
  induction zs with
  | nil => simpa [unionOf] using (Major.empty (F:=mark i))
  | cons B bs ih =>
    have ht := ih (fun D hd => hg D (List.mem_cons_of_mem _ hd))
    rw [List.filter_cons]
    split
    · next he =>
      have hz : Meter.bucketWidth (Meter.series p) (sheet g r B) = 0 := by
        simpa [choose,charged] using he
      let s := TinyNative.Index.mk Quick.empty Quick.empty
      have a := gone h k hv hp s i B (hg B (List.mem_cons_self ..)) hz
      have e : unionOf Q v u (B :: (bs.filter fun B => !(choose g r p B))) =
          domain Q v u B ∪ unionOf Q v u (bs.filter fun B => !(choose g r p B)) := by
        ext x
        simp [unionOf,or_and_right,exists_or]
      rw [e]
      simpa using a.union ht
    exact ht

theorem trim (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hv : ∀ i, Tiny.partner i → v i = 0)
    (hp : ∀ i, u i ≤ (p i:ℝ)) (hg : ∀ B ∈ zs, B.Good) (hs : Safe Q v u zs) :
    Safe Q v u (zs.filter (choose g r p)) := by
  intro i x m
  have a := cut h k hv hp hg i
  have b := a.union m
  rw [zero_add] at b
  apply hs
  apply b.restrict
  rintro y ⟨B,hB,hy⟩
  by_cases hc : choose g r p B = true
  · exact Or.inr ⟨B,List.mem_filter.mpr ⟨hB,hc⟩,hy⟩
  exact Or.inl ⟨B,List.mem_filter.mpr ⟨hB,by simpa using hc⟩,hy⟩

def active (g : Base) (r : TinyNative.Delta.Rates) (p : Axis → ℚ) (W : Walk) :=
  ((pieces W).filter (enabled · g)).filter (choose g r p)

theorem refresh {W : Walk} {U : Leg → ℚ}
    (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hw : reached W U = true) (hu : Inside Q.T U) (hv : ∀ i, Tiny.partner i → v i = 0)
    (hp : ∀ i, u i ≤ (p i:ℝ)) :
    Holds Q v u g₁ r ((active g r p W).map (sheet g₁ r)) := by
  have hg : ∀ B ∈ (pieces W).filter (enabled · g), B.Good :=
    fun B hB => B.good hw (List.mem_filter.mp hB).1
  refine ⟨_,fun B hB => hg B (List.mem_filter.mp hB).1,?_,init _ _⟩
  exact trim h k hv hp hg (beginWith h hw hu)

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Cove
end
end N18.Interpolation.LabelLaw.Ball
