import N18.Radial.ChartMidMeridianAsidePiece

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


def unionOf (Q : Scenario) (v u : Axis → ℝ) (zs : List Patch) : Set Table :=
  {x | ∃ B ∈ zs, x ∈ domain Q v u B}

theorem folded {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
    {v u : Axis → ℝ} {kept : List Meter.Bucket} {p : Axis → ℚ}
    (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hv : ∀ i, Tiny.partner i → v i = 0)
    (hp : ∀ i, u i ≤ (p i:ℝ)) (zs : List Patch) (hg : ∀ B ∈ zs, B.Good)
    (hs : Valid u (zs.map (sheet g r)) kept) (s : Meter.Grid) (i : Axis) :
    Major (unionOf Q v u zs) (mark i)
      (value (kept.foldl (Meter.collect (Meter.series p)) s) i - value s i) := by
  induction zs generalizing s kept with
  | nil =>
    rw [List.map_nil] at hs
    cases hs
    simpa [unionOf] using (Major.empty (F:=mark i))
  | cons B bs ih =>
    have e : unionOf Q v u (B :: bs) = domain Q v u B ∪ unionOf Q v u bs := by
      ext x
      simp [unionOf,or_and_right,exists_or]
    rw [e]
    have hh : ∀ D ∈ bs, D.Good := fun D hd => hg D (List.mem_cons_of_mem _ hd)
    rw [List.map_cons] at hs
    cases hs with
    | keep b tail =>
      rw [List.foldl_cons]
      have x := one h k hv hp s i B (hg _ (List.mem_cons_self ..))
      have y := ih hh tail (Meter.collect (Meter.series p) s (sheet g r B))
      exact (x.union y).widen (by linarith only)
    | skip b q hq hz tail =>
      have x := gone h k hv hq s i B (hg _ (List.mem_cons_self ..)) hz
      simpa only [zero_add] using x.union (ih hh tail s)

theorem measured {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
    {v u : Axis → ℝ} {W : Walk} {U : Leg → ℚ}
    {kept : List Meter.Bucket} {p : Axis → ℚ}
    (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hw : reached W U = true)
    (hu : Inside Q.T U) (hv : ∀ i, Tiny.partner i → v i = 0)
    (state : Valid u (Meter.arrange (sheets g r W)) kept)
    (hp : ∀ i, u i ≤ (p i:ℝ)) :
    Charges (sublevel (remaining Q.T) (Q.residual v) u)
      (fun i => ((Aside.step kept p).1.get i:ℝ)) := by
  intro i
  rw [total]
  let s := TinyNative.Index.mk Quick.empty Quick.empty
  have he : s.get i = 0 := by
    change TinyNative.Delta.entry (if i.2.1 then Quick.empty else Quick.empty) i = 0
    simp only [ite_self,Arch.Fleet.empty_cell]
  let zs := (pieces W).filter (enabled · g)
  have hg : ∀ B ∈ zs, B.Good := fun B hB => B.good hw (List.mem_filter.mp hB).1
  have hs : Valid u (zs.map (sheet g r)) kept := by
    simp only [Meter.arrange,sheets_eq,List.map_map,Function.comp_def] at state
    exact state
  have m := folded h k hv hp zs hg hs s i
  have zz : value s i = 0 := by simp [value,he,Details.decode_zero]
  rw [zz,sub_zero] at m
  simp only [Meter.tally,Pole.Native.get_eq]
  apply m.restrict
  intro x hx
  obtain ⟨B,hB,hx'⟩ := Patch.cover hw hu hx.1
  exact ⟨B,List.mem_filter.mpr ⟨hB,Patch.possible h (B.good hw hB) hx'⟩,hx',hx.2⟩

end Chart.Tiny.Focus.LatitudeBand.Grid.Side
end
end N18.Interpolation.LabelLaw.Ball
