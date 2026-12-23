import N18.Radial.ChartBands

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Middle
open Chord Real

structure Outer (g : ℝ → ℝ → ℝ) (a b : ℕ) (v : List ℕ) (K L A : ℝ) : Prop where
  first : Nodes (g (3/50)) A (a::v)
  last : Nodes (g (7/100)) A (a::v)
  left : Bounded (g (3/50)) L a b
  right : Bounded (g (7/100)) L a b
  along : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) K (3/50) (7/100)

theorem Outer.bound {g : ℝ → ℝ → ℝ} {a b : ℕ} {v : List ℕ} {K L A c y : ℝ}
    (h : Outer g a b v K L A) (hc : c ∈ Icc (3/50:ℝ) (7/100))
    (hf : fineChain b a v = true) (hy : y ∈ Icc (angle a) (angle b))
    (hk : 0 ≤ K) (hl : 0 ≤ L)
    (he : -A + L*(19/1000)^2/8 + K*(7/100-3/50)^2/8 ≤ -1/200000) :
    g c y ≤ -1/200000 :=
  (segment (h.along _ hy) hk (fine_upper hf hl h.left h.first hy)
    (fine_upper hf hl h.right h.last hy) hc).trans he

def OuterGrid (g h : ℝ → ℝ → ℝ) :=
  Outer g 0 990000 fineLow (516/100) (271/100) (1/5100) ∧
  Outer h 990000 1000000 fineHigh (92/100) (265/100) (1/6500)

def InnerGrid (g h : ℝ → ℝ → ℝ) :=
  ((EquatorialGrid g ∨ RegularGrid g ∨ QuarterGrid g) ∧ PolarGrid h) ∨
    (FifthGrid g ∧ FifthPolar h) ∨
    (FineGrid g 0 990000 fineLow ∧ (FineGrid h 990000 1000000 fineHigh ∨ PoleMargins h))

variable {c t : ℝ} {g h : ℝ → ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include ht

theorem OuterGrid.bound (grid : OuterGrid g h) (hc : c ∈ Icc (3/50:ℝ) (7/100)) :
    (if t < 99/100 then g else h) c (arcsin t) ≤ -1/200000 := by
  split
  · refine grid.1.bound hc fine_low_spacing ?_ (by norm_num) (by norm_num) (by norm_num)
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.1]
  · refine grid.2.bound hc fine_high_spacing ?_ (by norm_num) (by norm_num) (by norm_num)
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.2]

theorem InnerGrid.bound (grid : InnerGrid g h) (hc : c ∈ Icc (0:ℝ) (3/50)) :
    (if t < 99/100 then g else h) c (arcsin t) ≤ -1/200000 := by
  rcases grid with ⟨a,b⟩|⟨a,b⟩|⟨a,b|b⟩
  · exact combined_grid a b hc ht
  · exact fifth_grid a b hc ht
  · exact fine_grid a b hc ht
  · exact extended_grid a b hc ht

end Chart.Middle
end
end N18.Interpolation.LabelLaw.Ball
