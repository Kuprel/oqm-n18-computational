import N18.Radial.ChartTinyFocusAmount
import N18.Radial.ChartTinySweep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta

def enabled (B : Patch) (g : Base) := B.cell.possible g (B.point g) B.L.ring.span

def table (g : Base) (r : TinyNative.Delta.Rates) (W : Walk) :=
  (pieces W).filterMap fun B =>
    Shifted.draw Pole.Native.table g r B.cell B.F.n B.L.ring.span

theorem table_eq (g : Base) (r : TinyNative.Delta.Rates) (W : Walk) :
    table g r W = ((pieces W).filter (enabled · g)).map (fun B => B.estimate g r) := by
  rw [table]
  generalize pieces W = L
  induction L with
  | nil => rfl
  | cons B L ih =>
    rw [List.filterMap_cons]
    have e : Shifted.draw Pole.Native.table g r B.cell B.F.n B.L.ring.span =
        if enabled B g then some (B.estimate g r) else none := rfl
    rw [e,ih]
    cases he : enabled B g <;> simp [he]

theorem totals {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
    {v : Axis → ℝ} {W : Walk} {U : Leg → ℚ}
    (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hw : reached W U = true)
    (hu : Inside Q.T U) (hv : ∀ i, Tiny.partner i → v i = 0) (p : Axis → ℚ) :
    Charges (sublevel (remaining Q.T) (Q.residual v) (fun i => (p i:ℝ)))
      (fun i => (Shifted.total (table g r W) p i:ℝ)) := by
  intro i
  simp only [Shifted.total,table_eq,List.map_map,Function.comp_def,Rat.cast_list_sum]
  refine Major.list (S := fun B : Patch =>
    sublevel (B.slab.points Q.T) (Q.residual v) (fun i => (p i:ℝ)))
    (c := fun B => ((B.estimate g r).amount p i:ℝ)) _ ?_ ?_
  · intro B hB
    exact Patch.charges h k (B.good hw (List.mem_filter.mp hB).1) hv p i
  intro x hx
  obtain ⟨B,hB,hx'⟩ := Patch.cover hw hu hx.1
  exact ⟨B,List.mem_filter.mpr ⟨hB,Patch.possible h (B.good hw hB) hx'⟩,hx',hx.2⟩

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
