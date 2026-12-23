import N18.Radial.ChartTinyDeltaCurrentBounds

namespace N18.Radial.TinyNative.Delta


namespace Current
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_eq get_ofFn)
open Arch.Fleet (radix_q rat_mono)

variable {P : Vane.Pane} {ps : List Vane.Pane}

theorem level_eq (U : Cells) (h : P ∈ ps) (i : Axis) (j : Fin 3) :
    let d := base U ps
    (level d ((grid d U).get i) (slice d P) j : ℚ) =
      Vane.level U i P j * ((unit d:ℚ)*d) := by
  simp only [level,Vane.level,slice,List.map_map]
  refine bound_eq (unit_pos U ps).le ?_ ?_
  · intro x hx
    exact cap_eq h U hx
  intro x _
  exact roof_eq (base_pos U ps) (grid_eq U ps i (x.1,true,j))
    (grid_eq U ps i (x.1,false,j)) P.y

theorem fee_eq (U : Cells) (h : P ∈ ps) (i : Axis) (j : Fin 3) :
    let d := base U ps
    (fee d ((grid d U).get i) (slice d P) j : ℚ) =
      Directed.fee U i P j * finalUnit d := by
  have e := max_eq (mul_nonneg (unit_pos U ps).le (base_pos U ps).le)
    (a := 0) (x := 0) (by rw [Int.cast_zero,zero_mul]) (level_eq U h i j)
  simp only [fee,Directed.fee,finalUnit,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    e,mass_eq h U]
  ring

theorem part_eq (U : Cells) (h : P ∈ ps) (i : Axis) :
    let d := base U ps
    (part d ((grid d U).get i) (slice d P) : ℚ) =
      Directed.part U i P * finalUnit d := by
  exact sums (fun j _ => fee_eq U h i j)

theorem quote_eq (U : Cells) (ps : List Vane.Pane) (i : Axis) :
    let d := base U ps
    quote d ((grid d U).get i) (ps.map (slice d)) = Directed.quote U i ps := by
  have h : (finalUnit (base U ps) : ℚ) ≠ 0 := by
    have hd := base_pos U ps
    have hu := unit_pos U ps
    rw [finalUnit,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
    exact (mul_pos (mul_pos hu hd) hd).ne'
  simp only [quote,Directed.quote,List.map_map]
  exact (div_eq_iff h).mpr (sums (fun _ hx => part_eq U hx i))

end Current
end N18.Radial.TinyNative.Delta
