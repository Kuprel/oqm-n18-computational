import N18.Radial.ChartLocal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Mesh

variable {I K : Type} (G : Grid I K) (W : K → ℝ) (m : Pair → K → ℝ)
    (F : ℝ → ℝ → Field)

def read (i : I) (j : Four) := G.sample (m j.1) W i j.2.1 j.2.2

def function (i : I) (z : Point) :=
  atTile (G.tile i) (F (z (false,false)) (z (false,true)) (G.kind i).1 (G.kind i).2)
    (z (true,false)) (z (true,true))

variable {x y a b : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)

theorem read_eq (i : I) :
    (stencil hx hy ha hb).value (read G W m i) =
      approx (G.tile i) (G.sample ((Mix.pair hx hy).merge m) W i) a b := by
  rw [stencil,Mix.prod_comm]
  simp only [read,Grid.sample,Mix.div_eq]
  rw [Mix.pair_value ha hb]
  rfl

variable {G W m F}

theorem upper_compare (h : ∀ i, Upper (function G F i) (read G W m i)) :
    Compare G W ((Mix.pair hx hy).merge m) (F x y) (fun z v => v ≤ z) := by
  intro i a ha b hb
  have u := (h i).bound hx hy ha hb
  rw [read_eq] at u
  exact u

theorem lower_compare (h : ∀ i, Lower (function G F i) (read G W m i)) :
    Compare G W ((Mix.pair hx hy).merge m) (F x y) (· ≤ ·) := by
  intro i a ha b hb
  have u := (h i).bound hx hy ha hb
  rw [read_eq] at u
  exact u

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
