import N18.Radial.ChartNorthTicket

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Mesh Chart.Series Fixed.Series Chart.Lattice First


def Closed (B : Block) (u : Cell) :=
  limits B = true ∧ ∃ (s n depth : ℕ) (X : Base.Data (design s))
    (H : Fast.Cache 13 Fast.Word) (V : Fast.Sheet (n+1)),
    0 < s ∧
    Base.read (design s) X = boxAt (Batch.outerEngine.formula B) (stride B) (design s) u ∧
    (∀ i, (H.get i).interval.Holds (157/100*rad u.bias.1)) ∧
    verify X H V (outerRates u.bias.1 u.bias.2) depth = true

theorem by_plan {P : Chart.Series.Plan} (h : Through P Closed)
    (hv : P.valid 0 1000000 60000 70000 = true) :
    Bridge.smallChecks := by
  intro p t hp ht _ _ _ _ _ _ _ _ h₀ h₁ _ E he
  have hc : bias p ∈ Icc (rad 60000) (rad 70000) := by
    constructor <;> norm_num [bias,rad] <;> linarith [hp.1,hp.2]
  have h' : Through P (fun B u => Range u B ∧ Closed B u) :=
    fun B b d u r => ⟨r, h B b d u r⟩
  obtain ⟨B,u,hu,hr,hl,s,n,depth,X,H,V,hs,hx,ha,hw⟩ := h'.apply hv ht hc
  have hf := Batch.Engine.outer.formula_ok hr
  exact outer_paid h₀ h₁ ht
    (outer_ticket hp ht hu hf (stride_ok hl hr) hs hx ha hw) he

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
