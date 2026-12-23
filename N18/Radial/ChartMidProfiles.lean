import N18.Radial.ChartMidGroups

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chord

variable {E : Set Table} {a b : ℕ} (hE : MeasurableSet E)
    (hm : NorthSize.q (northTag ⁻¹' E) ∈ Icc (massAt a) (massAt b))

include hE hm

def EquatorialRows (a b : ℕ) :=
  TwoRows false a b (0::lowerGrid) ∧
  Run false false a b 60000 1250 (0::baseGrid) ∧
  Run false false a b 60000 2300 (458600::denseGrid) ∧
  Run false false a b 60000 1250 (815063::endGrid) ∧
  Run false false a b 60000 2020 [984167,990000]

theorem EquatorialRows.valid (h : EquatorialRows a b) :
    Curvature.Equatorial (reading false false E) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  exact ⟨h0.valid hE hm,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h2.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h3.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h4.nodes hE hm at_four⟩

def RegularRows (a b : ℕ) :=
  TwoRows false a b (0::lowerGrid) ∧
  Run false false a b 60000 1250 (0::lowerGrid)

theorem RegularRows.valid (h : RegularRows a b) :
    Curvature.Regular (reading false false E) := by
  obtain ⟨h0,h1⟩ := h
  exact ⟨h0.valid hE hm,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_four⟩

def QuarterRows (a b : ℕ) :=
  Run false false a b 0 500 (0::lowerGrid) ∧
  Run false false a b 30000 645 (0::lowerGrid) ∧
  Run false false a b 30000 500 (0::baseGrid) ∧
  Run false false a b 60000 1250 (0::baseGrid) ∧
  Run false false a b 45000 1050 (458600::middleGrid) ∧
  Run false false a b 60000 4600 (458600::denseGrid) ∧
  Run false false a b 30000 500 (815063::outerGrid) ∧
  Run false false a b 60000 1250 (815063::outerGrid) ∧
  Run false false a b 60000 2020 [977012,984167,990000]

theorem QuarterRows.valid (h : QuarterRows a b) :
    Curvature.Quarter (reading false false E) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  exact ⟨by simpa only [Nat.cast_ofNat] using h0.nodes hE hm at_zero,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_two,
    by simpa only [Nat.cast_ofNat] using h2.nodes hE hm at_two,
    by simpa only [Nat.cast_ofNat] using h3.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h4.nodes hE hm at_three,
    by simpa only [Nat.cast_ofNat] using h5.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h6.nodes hE hm at_two,
    by simpa only [Nat.cast_ofNat] using h7.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h8.nodes hE hm at_four⟩

def PolarRows (a b : ℕ) :=
  TwoRows true a b (990000::upperGrid) ∧
  Run false true a b 60000 2020 (990000::polarBase) ∧
  Run false true a b 60000 2220 [1000000]

theorem PolarRows.valid (h : PolarRows a b) :
    Curvature.Polar (reading false true E) := by
  obtain ⟨h0,h1,h2⟩ := h
  exact ⟨h0.valid hE hm,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat,neg_div] using h2.nodes hE hm at_four _ List.mem_cons_self⟩

def FifthRows (a b : ℕ) :=
  FourRows false a b (0::lowerGrid) ∧
  Run false false a b 60000 1620 (0::baseGrid) ∧
  Run false false a b 60000 4600 (458600::denseGrid) ∧
  Run false false a b 60000 1620 (815063::outerGrid) ∧
  Run false false a b 60000 2100 [977012,984167,990000]

theorem FifthRows.valid (h : FifthRows a b) :
    Curvature.Fifth (reading false false E) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  exact ⟨h0.valid hE hm,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h2.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h3.nodes hE hm at_four,
    by simpa only [Nat.cast_ofNat] using h4.nodes hE hm at_four⟩

def FifthPoleRows (a b : ℕ) :=
  FourRows true a b (990000::upperGrid) ∧
  Run false true a b 60000 2100 (990000::upperGrid)

theorem FifthPoleRows.valid (h : FifthPoleRows a b) :
    Curvature.FifthPole (reading false true E) := by
  obtain ⟨h0,h1⟩ := h
  exact ⟨h0.valid hE hm,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_four⟩


end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
