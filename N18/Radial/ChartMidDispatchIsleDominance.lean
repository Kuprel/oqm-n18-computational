import N18.Radial.ChartMidDispatchIsleFaces
import N18.Radial.ChartLatitudeAligned

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Basal
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine

open First.Rules Chart.North

variable {n : ℕ} {pay : ByRule.Rule n} {L : Layout} {F : Field} {a : Fin 13 → ℝ}
    {H : Fast.Cache 13 Fast.Word} {X : Base.Data L}

open Fast.Refine.Latitude.LocalSplit (site_eq)
open Fast.Refine.Latitude.Isle



theorem dominates (k den : ℕ) (h : k < den) (x y : ℤ) :
    Turn.segment 0 1 x y ≤ Turn.segment k den x y := by
  rw [entire,Turn.segment]
  by_cases e : x ≤ y
  · simp only [if_pos e,min_eq_left e]
    split
    · exact le_rfl
    · split
      · exact e
      · rw [Int.le_ediv_iff_mul_le (by omega : (0:ℤ) < den)]
        have a := mul_nonneg (by omega : (0:ℤ) ≤ k) (by omega : 0 ≤ y-x)
        linarith
  · simp only [if_neg e,min_eq_right (by omega : y ≤ x)]
    split
    · omega
    · split
      · exact le_rfl
      · rw [Int.le_ediv_iff_mul_le (by omega : (0:ℤ) < den)]
        have a := mul_nonneg (by omega : (0:ℤ) ≤ (den:ℤ)-((k+1:ℕ):ℤ)) (by omega : 0 ≤ x-y)
        linarith

theorem coarse_ok (X Y : Base.Data L) (k den depth : ℕ) (v : L.Cells) (h : k < den) :
    Aligned (Fast.Refine.Latitude.Basal.quad (Base.prepare L (Turn.chord 0 1 X Y) 0 false depth) v)
      (plane L (Base.read L (Turn.chord k den X Y)) v) := by
  obtain ⟨i,j,a,b⟩ := quad_ok L (Turn.chord 0 1 X Y) depth v
  refine ⟨i,j,a,?_⟩
  intro s t
  have z := b s t
  refine ⟨z.first,z.second,z.nn,z.features,?_,z.fee⟩
  intro u
  refine (z.signed u).trans ?_
  simp only [plane,Base.plane,Slices.Patch.chord_ok]
  exact Fixed.real_le (dominates k den h _ _)

end Chart.First.Basal
end
end N18.Interpolation.LabelLaw.Ball
