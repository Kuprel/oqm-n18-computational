import N18.Radial.ChartStrideSin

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


open Chart.Series (Block edges Range)

def bottomOf : List ℤ → ℤ
  | [] => unit
  | x::xs => min x (bottomOf xs)

theorem bottomOf_le {α : Type} {a : α} {xs : List α} (f : α → ℤ) (h : a ∈ xs) :
    bottomOf (xs.map f) ≤ f a := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.map_cons,bottomOf]
    rcases List.mem_cons.mp h with rfl|e
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih e)

def dcLow (p : ℕ × ℕ) := ((Pay.ratio p.2).sub (Pay.ratio p.1)).a
def dtLow (p : ℕ × ℕ) := (stepSin p.1 p.2).a

def stride (B : Block) : Stride :=
  ⟨⟨bottomOf ((edges B.c₀ B.cs).map dcLow),(Pay.ratio B.dc).b⟩,
    ⟨bottomOf ((edges B.t₀ B.ts).map dtLow),(Pay.ratio B.dt).b⟩⟩

def limits (B : Block) :=
  (edges B.c₀ B.cs).all (fun p => decide (p.1 ≤ 70000 ∧ p.2 ≤ 70000)) &&
  (edges B.t₀ B.ts).all (fun p => decide (p.1 ≤ 1000000 ∧ p.2 ≤ 1000000))

theorem stride_ok {B : Block} (h : limits B = true) {u : Chart.Series.Cell}
    (hu : Range u B) : (stride B).Holds u := by
  obtain ⟨_,h₁,h₂,hc,ht⟩ := hu
  rw [limits,Bool.and_eq_true] at h
  have cl : u.bias.1 ≤ 70000 ∧ u.bias.2 ≤ 70000 :=
    of_decide_eq_true (List.all_eq_true.mp h.1 u.bias h₁)
  have tl : u.tilt.1 ≤ 1000000 ∧ u.tilt.2 ≤ 1000000 :=
    of_decide_eq_true (List.all_eq_true.mp h.2 u.tilt h₂)
  refine ⟨⟨?_,hc.2.trans (Pay.ratio_ok _).2⟩,⟨?_,ht.2.trans (Pay.ratio_ok _).2⟩,
    sub_nonneg.mp hc.1,sub_nonneg.mp ht.1,cl,tl⟩
  · exact (real_le (bottomOf_le dcLow h₁)).trans
      ((Pay.ratio_ok _).sub (Pay.ratio_ok _)).1
  · exact (real_le (bottomOf_le dtLow h₂)).trans
      ((stepSin_ok tl.1 tl.2).1.trans (Real.sin_le ht.1))

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
