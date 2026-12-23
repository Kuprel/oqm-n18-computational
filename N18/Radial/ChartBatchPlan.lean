import N18.Radial.ChartBatchEngine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


open Fixed.Series (Stride Formula endpoint stride limits stride_ok)
open Chart.Series (Block Cell Range edges Through)
open N18.Interpolation.LabelLaw.Ball.Offers (Patch highPairs outerPairs)
open Mesh (rad)


namespace Engine

def Lower (G : Engine) (l : Chart.Series.Plan) (r : ℕ) :=
  ∀ B ∈ l.leaves, G.within B = true ∧ ∃ s, 0 < s ∧
    All B (Below (G.formula B) (stride B) G.A s r)

def Upper (G : Engine) (p : Chart.Series.Plan) (l r : ℕ) :=
  ∀ B ∈ p.leaves, G.within B = true ∧ ∃ s, 0 < s ∧
    All B (Above (G.formula B) (stride B) G.A s l r)

variable {G : Engine} {P : Profile} {ps : List Patch} (h : G.Sound P ps)
    {p : Chart.Series.Plan} {l r : ℕ}
include h

theorem Sound.lower (e : G.Lower p r) :
    Chart.Series.Bottoms p P G.d ps (rad r) := by
  intro B hB _ u hu
  obtain ⟨m,s,hs,w⟩ := e B hB
  obtain ⟨v,b⟩ := bound m hu
  exact below_ok v hu hs h.matchQ h.bias h.rates (h.formula_ok hu) b (h.cover u) w

theorem Sound.upper (e : G.Upper p l r) :
    Chart.Series.Tops p P G.d ps (rad l) (rad r) := by
  intro B hB _ u hu
  obtain ⟨m,s,hs,w⟩ := e B hB
  exact above_ok (bound m hu).1 hu hs h.matchQ h.bias h.rates (h.formula_ok hu) w

end Engine
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
