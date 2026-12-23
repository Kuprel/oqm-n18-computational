import N18.Radial.ChartWindow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Real Bank Fixed Fixed.Circle

def frac (s b : Bool) (i : Fin 13) (x : ℝ) :=
  (x - low s b i)/(high s b i-low s b i)

def dist (s b : Bool) (i : Fin 13) :=
  (level (nextId s b i)).sub (level (startId s b i))

def fraction (s b : Bool) (i : Fin 13) (X : Interval) :=
  ((X.sub (level (startId s b i))).divide (dist s b i)).clamp

theorem dist_ok (s b : Bool) (i : Fin 13) :
    (dist s b i).Holds (high s b i - low s b i) :=
  (level_ok _).sub (level_ok _)

theorem dist_pos (s b : Bool) (i : Fin 13) : 0 < (dist s b i).a :=
  (pair_info s b i).2.2.2.2.2.2

theorem inside (s b : Bool) (i : Fin 13) {x : ℝ}
    (hx : x ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ)) :
    x ∈ Icc (low s b i) (high s b i) :=
  ⟨(window s b i).1.trans hx.1,hx.2.trans (window s b i).2⟩

theorem frac_range (s b : Bool) (i : Fin 13) {x : ℝ}
    (hx : x ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ)) :
    frac s b i x ∈ Icc (0:ℝ) 1 := by
  have h := sub_pos.mpr (room s b i)
  have f := inside s b i hx
  exact ⟨div_nonneg (sub_nonneg.mpr f.1) h.le,
    (div_le_one h).mpr (sub_le_sub f.2 le_rfl)⟩

theorem fraction_ok (s b : Bool) (i : Fin 13) {x : ℝ}
    (hx : x ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ)) {X : Interval} (h : X.Holds x) :
    (fraction s b i X).Holds (frac s b i x) :=
  (((h.sub (level_ok _)).divide (dist_ok s b i) (dist_pos s b i))).clamp (frac_range s b i hx)

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
