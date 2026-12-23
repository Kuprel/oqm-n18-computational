import N18.Radial.ChartStrideBlock

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Chart.Lattice
open Mesh (rad)


open Bank
open N18.Interpolation.LabelLaw.Ball.Offers (Patch)


structure Formula where
  inv : Interval
  north : Triple Library
  other : Triple Library
  inputs : Inputs

namespace Formula

def select (F : Formula) (s : Bool) := if s then F.north else F.other

def setup (d : ℚ) (p q : Ball.Data) (E : Inputs) : Formula :=
  let T (s : Bool) := Triple.catalog d (Three.ofData p s) (Three.ofData q s)
  ⟨coefficient d⁻¹,T true,T false,E⟩

structure Holds (F : Formula) (u : Chart.Series.Cell) (q : Ball.Data) (d : ℚ)
    (ps : List Patch) : Prop where
  inv : F.inv.Holds (d:ℝ)⁻¹
  select : ∀ s, F.select s = Triple.catalog d (Three.ofData (source u) s) (Three.ofData q s)
  inputs : F.inputs.test false ps = true

theorem setup_ok (u : Chart.Series.Cell) (q : Ball.Data) (d : ℚ)
    {ps : List Patch} {E : Inputs} (e : E.test false ps = true) :
    (setup d (source u) q E).Holds u q d ps := by
  refine ⟨?_,?_,e⟩
  · have h := coefficient_ok d⁻¹
    rwa [Rat.cast_inv] at h
  · intro s
    cases s <;> rfl

def rates (F : Formula) (g : Pair) (i : Fin 13) :=
  makeRates baseWords F.inputs F.inv g.1 g.2 i

theorem Holds.rates {F : Formula} {u : Chart.Series.Cell} {q : Ball.Data} {d : ℚ}
    {ps : List Patch} (h : F.Holds u q d ps) (g : Pair) (i : Fin 13) :
    (F.rates g i).Holds d ps g.1 g.2 i :=
  makeRates_ok baseWords_checked h.inputs h.inv _ _ _

end Formula
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
