import N18.Radial.ChartTinyArchVaneSignal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

def ask (U : Cells) (i : Axis) (y : Fast.Word) (j : Fin 3) (k : KeyId) :=
  Vane.roof y (U i (k,true,j)) (U i (k,false,j))

theorem ask_ok {R : Frame} {y : Fast.Word} {U : Cells} {K : Bank.Rates}
    (h : Phase.x R ∈ Icc (rat y.a:ℝ) (rat y.b:ℝ))
    (hu : ∀ i j, K i j ≤ U i j)
    (i : Axis) (j : Fin 3) (k : KeyId) :
    ((1+Phase.x R) * K i (k,true,j) + (1-Phase.x R) * K i (k,false,j))/2 ≤
      (ask U i y j k:ℝ) := by
  have hx : |Phase.x R| ≤ 1 := by rw [← longitude_eq]; exact Real.abs_cos_le_one _
  refine le_trans ?_ (vane_roof h _ _)
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (hu _ _) (by linarith [(abs_le.mp hx).1])
  exact mul_le_mul_of_nonneg_left (hu _ _) (by linarith [(abs_le.mp hx).2])

theorem level_ok {R : Frame} (hR : Interior R) (s b : Bool)
    {P : Vane.Pane} {U : Cells} {K : Bank.Rates}
    (h : Phase.x R ∈ Icc (rat P.y.a:ℝ) (rat P.y.b:ℝ))
    (he : Encloses P.e s b R) (hu : ∀ i j, K i j ≤ U i j) (i : Axis) (j : Fin 3) :
    one K i j (tag s b R) ≤
      (max (0:ℝ) (Vane.level U i P j) * 2) * Cap.shape j (Phase.x R^2) := by
  rw [expression hR,mul_assoc (max _ _)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (shape_nn R j))
  refine le_max_of_le_right ?_
  obtain ⟨_,v,he,hv⟩ := he
  refine le_trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (ask_ok h hu i j k) (hat_nn s b R k)) ?_
  have ht := value (ask U i P.y j) v (hat_nn s b R) hv (hat_one s b hR)
  simp only [Vane.level,ask,he,TinyNative.Delta.collect,List.map_map,Function.comp_def,
    segment] at ht ⊢
  exact ht

end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
