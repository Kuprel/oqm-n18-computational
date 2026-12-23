import N18.Radial.ChartAdaptivePrices

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Mesh Batch Chart.Lattice Fixed.Series Chart.Series


variable {G : Engine} {P : Profile} {ps : List Offers.Patch} (h : G.Sound P ps)
    {p : Chart.Series.Plan} {l r : ℕ}

include h

theorem lower (e : ∀ B ∈ p.leaves, Done G 0 r false B) :
    Bottoms p P G.d ps (rad r) := by
  intro B hB _ u hu
  obtain ⟨m,z⟩ := e _ hB
  obtain ⟨s,hs,w⟩ := z u hu
  obtain ⟨v,b⟩ := Engine.bound m hu
  let F := G.formula B
  have d (j : Box.Pair) : ∃ Q : Quote,
      Q.bottom (design s) (F.under (stride B) (design s) u Balance.floorWord j)
        (G.A (endpoint u.bias j.1)) r = true := w j
  choose Q test using d
  let O := fun j => (Q j).offer (design s) (F.under (stride B) (design s) u Balance.floorWord j)
  exact (h.cover u).bottom h.matchQ h.bias (stride_ok v hu) b (h.formula_ok hu) hs O G.A r h.rates
    (fun j => ((Q j).bottom_ok _ _ _ _ (test j)).1)
    (fun j => ((Q j).bottom_ok _ _ _ _ (test j)).2) (fun _ _ => le_rfl)

theorem upper (e : ∀ B ∈ p.leaves, Done G l r true B) :
    Tops p P G.d ps (rad l) (rad r) := by
  intro B hB _ u hu
  obtain ⟨m,z⟩ := e _ hB
  obtain ⟨s,hs,w⟩ := z u hu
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

end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
