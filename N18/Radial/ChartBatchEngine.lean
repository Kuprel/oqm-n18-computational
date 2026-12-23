import N18.Radial.ChartBatchPanel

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


structure Engine where
  q : Ball.Data
  d : ℚ
  E : Bank.Inputs
  A : ℕ → ArrayK

def innerEngine : Engine := ⟨Records.high,3/50,highWords,Pay.inner⟩
def outerEngine : Engine := ⟨Records.outer,7/100,wideWords,Pay.outer⟩

namespace Engine

def formula (G : Engine) (B : Block) :=
  Formula.setup G.d (if B.polar then Records.polar else Records.low) G.q G.E

structure Sound (G : Engine) (P : Profile) (ps : List Patch) : Prop where
  matchQ : Box.Matches G.q P
  bias : (G.d:ℝ) ∈ Ioc (0:ℝ) 1
  checked : G.E.test false ps = true
  rates : ∀ c, Pay.Matrix (G.A c) (rad c/G.d) ps
  cover : ∀ u : Cell, Balance.Covers (Box.source u) G.q G.d ps

theorem inner : Sound innerEngine Chart.high highPairs := by
  refine ⟨Box.high_match,?_,highWords_checked,?_,Balance.inner⟩
  · norm_num [innerEngine]
  · intro c
    simp only [innerEngine,Rat.cast_div,Rat.cast_ofNat]
    exact Pay.has_inner c

theorem outer : Sound outerEngine Chart.wide outerPairs := by
  refine ⟨Box.wide_match,?_,wideWords_checked,?_,Balance.outer⟩
  · norm_num [outerEngine]
  · intro c
    simp only [outerEngine,Rat.cast_div,Rat.cast_ofNat]
    exact Pay.has_outer c

variable {G : Engine} {B : Block} {u : Cell} {P : Profile} {ps : List Patch}

theorem Sound.formula_ok (h : G.Sound P ps) (hu : Range u B) :
    (G.formula B).Holds u G.q G.d ps := by
  have e : (if B.polar then Records.polar else Records.low) = Box.source u := by
    rw [Box.source,hu.1]
  rw [formula,e]
  exact Formula.setup_ok u _ _ h.checked

def within (G : Engine) (B : Block) :=
  limits B && (B.c₀::B.cs).all fun x => decide (Pay.resolution x ≤ G.d)

theorem bound (h : G.within B = true) (hu : Range u B) :
    limits B = true ∧ rad u.bias.2 ≤ G.d := by
  rw [within,Bool.and_eq_true] at h
  have m : u.bias.2 ∈ B.c₀::B.cs := end_mem hu.2.1 true
  have v : Pay.resolution u.bias.2 ≤ G.d := of_decide_eq_true (List.all_eq_true.mp h.2 _ m)
  exact ⟨h.1,by rw [← Pay.res_ok];exact Rat.cast_le.mpr v⟩

end Engine
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
