import N18.Radial.ChartByNodes

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Mesh Batch Chart.Lattice Fixed.Series Chart.Series


structure Patch where
  step : ℕ
  biases : List ℕ
  tilts : List ℕ

def Patch.has (w : Patch) (c t : Side) :=
  decide (0 < w.step ∧ c.1 ∈ w.biases ∧ c.2 ∈ w.biases ∧ t.1 ∈ w.tilts ∧ t.2 ∈ w.tilts)

def cover (B : Block) (ws : List Patch) :=
  (edges B.c₀ B.cs).all fun c =>
    (edges B.t₀ B.ts).all fun t => ws.any fun w => w.has c t

variable {B : Block} {G : Engine} {l q : ℕ} {top : Bool} {ws : List Patch}

def Priced (G : Engine) (l q : ℕ) (top : Bool) (B : Block) (w : Patch) :=
  ∀ c ∈ w.biases, Fast.ForTilts w.step l q c top G B w.tilts

def Done (G : Engine) (l q : ℕ) (top : Bool) (B : Block) :=
  G.within B = true ∧ ∀ u, Range u B → ∃ s, 0 < s ∧ ∀ j : Box.Pair,
    Fast.condition s l q (endpoint u.bias j.1) (endpoint u.tilt j.2) top G B

theorem common (h : Fast.Complete l q top G B) : Done G l q top B := by
  obtain ⟨e,s,hs,f⟩ := h
  exact ⟨e,fun _ hr => ⟨s,hs,fun j =>
    f _ (end_mem hr.2.1 _) _ (end_mem hr.2.2.1 _)⟩⟩

theorem combine (e : G.within B = true) (v : cover B ws = true)
    (h : ∀ w ∈ ws, Priced G l q top B w) : Done G l q top B := by
  refine ⟨e,?_⟩
  intro u r
  have a := List.all_eq_true.mp (List.all_eq_true.mp v _ r.2.1) _ r.2.2.1
  obtain ⟨w,hw,hc⟩ := List.any_eq_true.mp a
  obtain ⟨hs,b₀,b₁,t₀,t₁⟩ := of_decide_eq_true hc
  refine ⟨w.step,hs,?_⟩
  rintro ⟨i,j⟩
  exact h w hw _ (by cases i <;> assumption) _ (by cases j <;> assumption)

end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
