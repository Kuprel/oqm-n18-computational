import N18.Radial.ChartAdaptivePanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.Sector
open Mesh Batch Chart.Lattice Fixed.Series Chart.Series


variable {B : Block} {G : Engine} {l q : ℕ} {top : Bool} {ws : List Patch}

def Priced (G : Engine) (l q : ℕ) (top : Bool) (B : Block) (w : Patch) :=
  ∀ c ∈ w.biases, Fast.ForTilts w.step l q c top G B w.tilts

def Ready (G : Engine) (l q : ℕ) (top : Bool) (B : Block) :=
  G.within B = true ∧ ∀ u, Range u B → 5000 < u.bias.2 → ∃ s, 0 < s ∧ ∀ j : Box.Pair,
    Fast.condition s l q (endpoint u.bias j.1) (endpoint u.tilt j.2) top G B

def covered (B : Block) (ws : List Patch) :=
  (edges B.c₀ B.cs).all fun c =>
    (edges B.t₀ B.ts).all fun t => decide (c.2 ≤ 5000) || ws.any fun w => w.has c t

theorem ofDone (a : Done G l q top B) : Ready G l q top B :=
  ⟨a.1,fun u h _ => a.2 u h⟩

theorem common (h : Fast.Complete l q top G B) : Ready G l q top B := by
  obtain ⟨e,s,hs,f⟩ := h
  exact ⟨e,fun _ hr _ => ⟨s,hs,fun j =>
    f _ (end_mem hr.2.1 _) _ (end_mem hr.2.2.1 _)⟩⟩

theorem combine (e : G.within B = true) (v : covered B ws = true)
    (h : ∀ w ∈ ws, Priced G l q top B w) : Ready G l q top B := by
  refine ⟨e,?_⟩
  intro u r above
  have a := List.all_eq_true.mp (List.all_eq_true.mp v _ r.2.1) _ r.2.2.1
  have hn : ¬u.bias.2 ≤ 5000 := by omega
  simp only [hn,decide_false,Bool.false_or] at a
  obtain ⟨w,hw,hc⟩ := List.any_eq_true.mp a
  obtain ⟨hs,b₀,b₁,t₀,t₁⟩ := of_decide_eq_true hc
  refine ⟨w.step,hs,?_⟩
  rintro ⟨i,j⟩
  exact h w hw _ (by cases i <;> assumption) _ (by cases j <;> assumption)

variable {G : Engine} {P : Profile} {ps : List Offers.Patch} (h : G.Sound P ps)
    {p : Chart.Series.Plan} {l r : ℕ}

include h

theorem upper (e : ∀ B ∈ p.leaves, Ready G l r true B) :
    Through p fun _ u => 5000 < u.bias.2 → (u.panel P G.d).UpperTest ps (rad l) (rad r) := by
  intro B hB _ u hu above
  obtain ⟨m,z⟩ := e _ hB
  obtain ⟨s,hs,w⟩ := z u hu above
  have v := (Engine.bound m hu).1
  let F := G.formula B
  have d (j : Box.Pair) : ∃ Q : Quote,
      Q.top (design s) (F.over (stride B) (design s) u j)
        (G.A (endpoint u.bias j.1)) r s l = true := w j
  choose Q test using d
  let O := fun j => (Q j).offer (design s) (F.over (stride B) (design s) u j)
  exact (h.formula_ok hu).top (stride_ok v hu) h.matchQ h.bias.1.ne' hs O G.A r h.rates
    (fun j => ((Q j).top_ok _ _ _ _ _ _ (test j)).1) l (fun j => (Q j).gamma)
    (fun j => ((Q j).top_ok _ _ _ _ _ _ (test j)).2) (fun _ _ => le_rfl)

end Chart.Adaptive.Sector
end
end N18.Interpolation.LabelLaw.Ball
