import N18.Radial.ChartTinyArchRidge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


theorem firstY_mem (g : Base) (b : BandData) {l u : ℚ} (h : l ≤ u) :
    firstY g b l u ∈ Icc l u := by
  rw [firstY]
  split
  · exact ⟨le_rfl,h⟩
  rw [Beam.breakpoint]
  split
  · exact ⟨le_min h (le_max_left _ _),min_le_left _ _⟩
  exact ⟨h,le_rfl⟩

def Alone (p : Values) := ∀ i, partner i → vector p i = 0

theorem beam_times (L : Beam) (a : ℚ) (y : ℝ) :
    beam (L.times a) y = a * beam L y := by simp [beam,Beam.times,mul_add,mul_assoc]

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p : Values}

theorem partner_due (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north ≠ true) (hp : Alone p) (h₀ : 0 ≤ l) {f : ℚ}
    (hf : l ≤ f) {x : Table} (hx : x ∈ (panel Q.T B f u).cut 1) :
    beam ((ridge g (directions B) l u).times (lead r g (directions B) l u))
      (B.ring.y Q.T x.1.1) ≤ due Q p x := by
  have hz := B.sector.other _ hx.1.1 (fun e => hn ((north_iff B).mpr e))
  have hi : x ∈ B.sector.area Q.T l u :=
    ⟨hx.1.1.1,⟨(Rat.cast_le.mpr hf).trans hx.1.1.2.1.1,hx.1.1.2.1.2⟩,hx.1.1.2.2⟩
  have hv := sight h hb hi
  have hy : 0 ≤ B.ring.y Q.T x.1.1 := (Rat.cast_nonneg.mpr h₀).trans hi.2.1.1
  have ha : (0:ℝ) ≤ lead r g (directions B) l u := Rat.cast_nonneg.mpr (toll_nn ..)
  have hb' : (0:ℝ) ≤ follow r g (directions B) l u := Rat.cast_nonneg.mpr (toll_nn ..)
  rw [beam_times,due,bill_partner hp hz,sub_zero,congrArg Q.f (B.sector.tag_eq _ hi)]
  refine le_trans ?_ (full_price h k hx.1.2 hv hy)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    ((ridge_le h hv hy).trans (le_max_right _ _)) ha)
    (mul_nonneg hb' (le_max_left ..))

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
