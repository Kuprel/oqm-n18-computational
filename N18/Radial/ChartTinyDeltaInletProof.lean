import N18.Radial.ChartTinyDeltaInletPair

namespace N18.Radial.TinyNative.Delta

namespace Inlet
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)
open Arch.Fleet (radix_q)

theorem top_eq (p : Pair) (z : Fast.Word) (i : Key) (x y : ℤ) :
    Ticks.decode (Current.unit (ledger p).d) (price x y (roofAt (ledger p) z i)) =
      (Weights.mk (rat x) (rat y)).price ((p.rate z).get i) := by
  simp only [price,(decode_mono p).map_max,pair_eq,Weights.price]

theorem charge_eq (p : Pair) (q : Weights) (y : Fast.Word) (i : Key) :
    charge p (ledger p) q y i = Breeze.charge p q y i := by
  simp only [charge]
  split
  · next h =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    rw [top_eq,Ticks.exactAt_eq a,Ticks.exactAt_eq b,Breeze.charge_eq]
  rfl

theorem debit_eq (D : Key → Node) (e : Envelope) (p : Pair) (y : Fast.Word) (l : ℚ) :
    debit D e p (ledger p) y l = Breeze.debit D e p y l := by
  simp only [debit,charge_eq,Breeze.debit]

theorem rows_eq (s : ℚ) (d : Desk) (p : Pair) (ts : List Sky.Tile) :
    rows s d p ts = Cloud.rows s d p ts := by
  simp only [rows,Cloud.rows,retain,Sky.retain,debit_eq]

theorem check_eq (s : ℚ) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :
    check s x a j n qs = Cloud.check s x a j n qs := by
  simp only [check,Cloud.check,rows_eq]

end Inlet
end N18.Radial.TinyNative.Delta
