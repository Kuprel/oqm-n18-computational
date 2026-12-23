import N18.Radial.ChartAssembly

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

open Phase N18.Interpolation.LabelLaw.Ball.Offers
variable (L : Layout)

def bill (v : Box.Pair → L.Sites → ℝ) (a : Box.Pair) (k : L.Sites) :=
  v a k * L.weight k

def corner (v : Box.Pair → L.Sites → ℝ) (x : L.Cells) (f : Box.Four) :=
  v f.1 (L.location x f.2.1 f.2.2)

theorem read (v : Box.Pair → L.Sites → ℝ) (x : L.Cells) :
    Box.read L.grid L.weight (L.bill v) x = L.corner v x := by
  funext f
  rw [Box.read,Grid.sample,bill,mul_div_cancel_right₀ _ (L.weights.positive _).ne']
  rfl

variable {P : Panel} {ps : List Patch} {l δ t d : ℝ}
    (h : ps.all Bank.matchPair = true) (hd : ∀ i, L.dy i ≤ d)
    (v : Box.Pair → L.Sites → ℝ)

include h hd

theorem upper (ht : t + sizeError d ≤ l)
    (prices : ∀ j, Over L.columns L.payload t δ (P.vertexRate j) ps (L.bill v j))
    (boxes : ∀ x, Box.Upper (Box.function L.grid P.surface x) (L.corner v x)) :
    P.UpperTest ps l δ := by
  refine ⟨L.Cells,L.Sites,inferInstance,inferInstance,inferInstance,
    L.grid,L.weight,L.payload,sizeError d,t,Lattice.list,L.columns,L.bill v,
    ht,L.assemble h hd,prices,?_⟩
  intro x
  rw [L.read]
  exact boxes x

theorem lower
    (prices : ∀ j, Under L.columns L.payload δ (P.vertexRate j) ps (L.bill v j))
    (boxes : ∀ x, Box.Lower (Box.function L.grid (P.excess ps) x) (L.corner v x)) :
    P.LowerTest ps δ := by
  refine ⟨L.Cells,L.Sites,inferInstance,inferInstance,inferInstance,
    L.grid,L.weight,L.payload,sizeError d,Lattice.list,L.columns,L.bill v,
    L.assemble h hd,prices,?_⟩
  intro x
  rw [L.read]
  exact boxes x

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball
