import N18.Radial.ChartMidMeridianGale
import N18.Radial.ChartMidMeridianBriskLoop
import N18.Radial.ChartLatitudeMeridianMintNumbers

namespace N18.Radial.TinyNative.Delta.Meridian.Gale
open Shifted Quick Fast Brisk
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (sum_eq)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem widths_eq (s : Pact.Ledger) (p : Axis → ℚ) :
    widths (prepare s) p = Pact.widths s p := by
  simp only [widths,prepare,Pact.widths,List.map_map,Function.comp_def,size_eq]
  rfl

theorem dot_eq (t : Vec) (U : Cells) (m : Axis → ℚ) (i : Axis) :
    dot (Mint.prepare t U) (Mint.funds m) i =
      TinyNative.sum (fun j => if j.1.val < 9 then U i j * m j else 0) := by
  dsimp only [dot]
  rw [div_eq_iff (mul_pos (Mint.d_pos t U) (Mint.n_pos m)).ne',
    Mint.add_eq,sum_eq,sum_eq,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : j.1.val < 9
  · rw [if_pos h,if_pos h,Int.cast_mul,Mint.kernel,Mint.value]
    exact mul_mul_mul_comm _ _ _ _
  rw [if_neg h,if_neg h,Int.cast_zero,zero_mul]

theorem direct_eq (t : Vec) (U : Cells) (s : Pact.Ledger) (w : List ℤ)
    (m p : Axis → ℚ) :
    direct (Mint.prepare t U) s w (Mint.funds m) p = Pact.direct U s w m p := by
  funext i
  simp only [direct,Pact.direct,dot_eq]

theorem prices_eq (t : Vec) (U : Cells) (s : Pact.Ledger) (u m p : Axis → ℚ) :
    prices (Mint.board t U) s (prepare s) u m p = Pact.refinePrices U s u m p := by
  simp only [prices,Pact.refinePrices,Mint.board,widths_eq,direct_eq]

end N18.Radial.TinyNative.Delta.Meridian.Gale
