import N18.Radial.ChartTinyFocusTally
import N18.Radial.ChartTinyArchSurfRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta
set_option maxRecDepth 3000
set_option maxHeartbeats 750000

def tracks (W : Walk) : List Shifted.Track :=
  Leg.all.map fun L => ⟨Pole.Native.kind L.ring.C,L.ring.b,L.ring.pos,L.e,L.choice,L.ring.span,W L⟩

def sheets (g : Base) (r : TinyNative.Delta.Rates) (W : Walk) :=
  Shifted.book Pole.Native.table g r (tracks W)

private theorem filter_flat {α β γ : Type} (l : List α) (f : α → List β) (j : β → Option γ) :
    (l.flatMap f).filterMap j = l.flatMap (fun a => (f a).filterMap j) := by
  induction l <;> simp_all

private theorem map_before {α β γ : Type} (l : List α) (f : α → β) (j : β → Option γ) :
    (l.map f).filterMap j = l.filterMap (fun a => j (f a)) := by
  induction l <;> simp_all [List.filterMap_cons]

theorem sheets_eq (g : Base) (r : TinyNative.Delta.Rates) (W : Walk) :
    sheets g r W = ((pieces W).filter (enabled · g)).map (fun B => B.meanPanel g r) := by
  let f := fun B : Patch => Shifted.drawMean Pole.Native.table g r B.cell B.F.n B.L.ring.span
  have hs : sheets g r W = (pieces W).filterMap f := by
    simp only [sheets,tracks,Shifted.book,Arch.Fleet.ring_eq,Arch.Fleet.arcs_eq,
      Quick.arcRow,List.flatMap_map,pieces,filter_flat,map_before]
    rfl
  rw [hs]
  generalize pieces W = L
  induction L with
  | nil => rfl
  | cons B L ih =>
    rw [List.filterMap_cons]
    have e : f B = if enabled B g then some (B.meanPanel g r) else none := rfl
    rw [e,ih]
    cases he : enabled B g <;> simp [he]

theorem total_mean {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
    {v : Axis → ℝ} {W : Walk} {U : Leg → ℚ}
    (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hw : reached W U = true)
    (hu : Inside Q.T U) (hv : ∀ i, Tiny.partner i → v i = 0) (p : Axis → ℚ) :
    Charges (sublevel (remaining Q.T) (Q.residual v) (fun i => (p i:ℝ)))
      (fun i => (Shifted.billTotal (sheets g r W) p i:ℝ)) := by
  intro i
  simp only [Shifted.billTotal,sheets_eq,List.map_map,Function.comp_def,Rat.cast_list_sum]
  refine Major.list (S := fun B : Patch =>
    sublevel (B.slab.points Q.T) (Q.residual v) (fun i => (p i:ℝ)))
    (c := fun B => (Shifted.improved (B.meanPanel g r) p i:ℝ)) _ ?_ ?_
  · intro B hB
    exact Patch.improved h k (B.good hw (List.mem_filter.mp hB).1) hv p i
  intro x hx
  obtain ⟨B,hB,hx'⟩ := Patch.cover hw hu hx.1
  exact ⟨B,List.mem_filter.mpr ⟨hB,Patch.possible h (B.good hw hB) hx'⟩,hx',hx.2⟩

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
