import N18.Radial.ChartCurvaturePanel
import N18.Radial.ChartBatchPoint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Real Chord Mesh N18.Interpolation.LabelLaw.Ball.Offers


open Series (Cell Block Range)
open Fixed.Series (endpoint edge_value)

def startProfile (b : Bool) : Profile := if b then Middle.polar else Middle.regular

theorem starting_of {u : Cell} {B : Block} (hu : Range u B) :
    u.starting = startProfile B.polar := by
  rw [Series.Cell.starting,hu.1]
  rfl

structure Envelope (B : Block) (T : Profile) (d K L : ℝ) : Prop where
  nn : 0 ≤ K ∧ 0 ≤ L
  bias : ∀ {ps : List Patch} {E : Set Table}, MeasurableSet E →
    ∀ {u : Cell}, Range u B → ∀ y ∈ Icc (angle u.tilt.1) (angle u.tilt.2),
      Support (fun c => Middle.row T d ps E (startProfile B.polar) c y) K
        (rad u.bias.1) (rad u.bias.2)
  tilt : ∀ {ps : List Patch} {E : Set Table}, MeasurableSet E →
    ∀ {u : Cell}, Range u B → ∀ c ∈ B.c₀::B.cs,
      Support (Middle.row T d ps E (startProfile B.polar) (rad c)) L
        (angle u.tilt.1) (angle u.tilt.2)

def Checks (B : Block) (T : Profile) (d : ℝ) (ps : List Patch) (l r ε : ℝ) :=
  ∀ c ∈ B.c₀::B.cs, ∀ t ∈ B.t₀::B.ts,
    ∀ E, MeasurableSet E → NorthSize.q (northTag ⁻¹' E) ∈ Icc l r →
    Middle.row T d ps E (startProfile B.polar) (rad c) (angle t) ≤ -ε

theorem Envelope.margins {B : Block} {T : Profile} {ps : List Patch} {d K L l r : ℝ}
    (h : Envelope B T d K L) (m : Checks B T d ps l r (expense B K L))
    {u : Cell} (hu : Range u B) : (u.panel T d).Margins ps l r := by
  intro E he hs
  have hc : ∀ y ∈ Icc (angle u.tilt.1) (angle u.tilt.2),
      Support (fun c => Middle.row T d ps E u.starting c y) K (rad u.bias.1) (rad u.bias.2) := by
    rw [starting_of hu]
    exact h.bias he hu
  have ht : ∀ i, Support (Middle.row T d ps E u.starting (u.C (Box.bit i))) L
      (angle u.tilt.1) (angle u.tilt.2) := by
    intro i
    rw [starting_of hu,Series.Cell.C,edge_value]
    exact h.tilt he hu _ (Batch.end_mem hu.2.1 i)
  have hk := h.nn.1
  have hl := h.nn.2
  refine ⟨_,_,?_,?_,panel_support hu hc ht,?_⟩
  · positivity
  · positivity
  intro i j
  rw [cell_test,starting_of hu,Series.Cell.C,Series.Cell.θ,edge_value,edge_value]
  have hn := m _ (Batch.end_mem hu.2.1 i) _ (Batch.end_mem hu.2.2.1 j) E he hs
  exact (add_le_add hn (panel_cost hu hk hl)).trans_eq (neg_add_cancel _)

theorem all_margins {P : Series.Plan} {T : Profile} {ps : List Patch} {d l r : ℝ}
    (h : ∀ B ∈ P.leaves, ∃ K L, Envelope B T d K L ∧ Checks B T d ps l r (expense B K L)) :
    Series.Margins P T d ps l r := by
  intro B hb _ u hu
  obtain ⟨_,_,g,m⟩ := h B hb
  exact g.margins m hu

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
