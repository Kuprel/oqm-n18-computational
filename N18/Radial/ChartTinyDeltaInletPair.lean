import N18.Radial.ChartTinyDeltaInlet
import N18.Radial.ChartTinyDeltaCloudProof
import N18.Radial.ChartTinyDeltaCurrentRoof

namespace N18.Radial.TinyNative.Delta

namespace Inlet
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)
open Arch.Fleet (radix_q)

set_option maxRecDepth 4096
theorem denoms_pos (p : Pair) : 0 < (Current.common (denoms p) : ℚ) :=
  Nat.cast_pos.mpr (Current.common_pos (denoms p))

theorem unit_pos (p : Pair) : 0 < (Current.unit (ledger p).d : ℚ) := by
  have h : 0 < ((ledger p).d : ℚ) := denoms_pos p
  have r := radix_q
  rw [Current.unit]
  push_cast
  exact mul_pos (mul_pos (by norm_num) h) r

theorem roof_eq (p : Pair) (z : Fast.Word) (i : Key) (j : Fin 3) :
    ((roofAt (ledger p) z i).get j : ℚ) =
      ((p.rate z).get i).get j * Current.unit (ledger p).d := by
  simp only [roofAt,Pair.rate,ledger,create,get_ofFn]
  refine Current.roof_eq (denoms_pos p) (Current.put_eq (qs := denoms p) ?_) (Current.put_eq (qs := denoms p) ?_) z
  · exact List.mem_flatMap.mpr ⟨(i,true,j),Current.axes_mem _,List.mem_cons_self ..⟩
  exact List.mem_flatMap.mpr ⟨(i,true,j),Current.axes_mem _,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

theorem pair_eq (p : Pair) (z : Fast.Word) (i : Key) (x y : ℤ) :
    Ticks.decode (Current.unit (ledger p).d) (pair x y (roofAt (ledger p) z i)) =
      atPair (rat x) (rat y) ((p.rate z).get i) := by
  have d := (unit_pos p).ne'
  have r := radix_q.ne'
  simp only [Ticks.decode,pair,atPair,Quick.sq,rat,← show radix = Fast.Word.unit by rfl]
  push_cast
  simp only [roof_eq]
  field_simp

theorem decode_mono (p : Pair) : Monotone (Ticks.decode (Current.unit (ledger p).d)) := by
  intro x y h
  have d := unit_pos p
  have r := radix_q
  refine div_le_div_of_nonneg_right (Int.cast_le.mpr h) ?_
  unfold Quick.sq
  push_cast
  positivity

end Inlet
end N18.Radial.TinyNative.Delta
