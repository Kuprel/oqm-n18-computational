import N18.Radial.ChartConcave

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Mesh Finset

abbrev Pair := Bool × Bool
abbrev Four := Pair × Pair
abbrev Point := Pair → ℝ

def make (x y a b : ℝ) : Point := fun i =>
  if i.1 then chooseSide a b i.2 else chooseSide x y i.2

def bit (i : Bool) : ℝ := if i then 1 else 0

def vertex (i : Four) := make (bit i.1.1) (bit i.1.2) (bit i.2.1) (bit i.2.2)

theorem bit_mem (i : Bool) : bit i ∈ Icc (0:ℝ) 1 := by cases i <;> simp [bit]

variable {x y a b : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)

include hx hy ha hb in
theorem make_mem : make x y a b ∈ cube Pair := by
  constructor <;> rintro ⟨s,t⟩ <;> cases s <;> cases t <;>
    first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2 | exact ha.1 | exact ha.2 |
      exact hb.1 | exact hb.2

theorem vertex_mem (i : Four) : vertex i ∈ cube Pair :=
  make_mem (bit_mem _) (bit_mem _) (bit_mem _) (bit_mem _)

def stencil := (Mix.pair hx hy).prod (Mix.pair ha hb)

theorem center : (stencil hx hy ha hb).merge vertex = make x y a b := by
  ext i
  rcases i with ⟨s,t⟩
  cases s <;> cases t <;>
    simp only [stencil,Mix.merge,Mix.prod_value,Mix.pair_value,vertex,make,bit,chooseSide,
      Bool.false_eq_true,if_false,if_true,bilinear,blend] <;> ring

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
