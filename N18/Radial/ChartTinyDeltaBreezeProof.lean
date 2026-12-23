import N18.Radial.ChartTinyDeltaBreeze
import N18.Radial.ChartTinyArchVaneRows

namespace N18.Radial.TinyNative.Delta


namespace Breeze
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)

theorem roof_eq (y : Fast.Word) (a b : ℚ) :
    roof y a b = Vane.roof y a b := by
  rw [roof,Vane.roof,Vane.mix,Vane.mix]
  rcases le_total y.a y.b with h|h
  · rw [min_eq_left h,max_eq_right h]
    split
    · next e =>
      rw [max_eq_left (by linarith only [mul_nonneg (sub_nonneg.mpr (Arch.Fleet.rat_mono h)) (sub_nonneg.mpr e)])]
      ring
    next e =>
      rw [max_eq_right (by linarith only [mul_nonneg (sub_nonneg.mpr (Arch.Fleet.rat_mono h)) (sub_nonneg.mpr (le_of_not_ge e))])]
      ring
  rw [min_eq_right h,max_eq_left h]
  split
  · next e =>
    rw [max_eq_right (by linarith only [mul_nonneg (sub_nonneg.mpr (Arch.Fleet.rat_mono h)) (sub_nonneg.mpr e)])]
    ring
  next e =>
    rw [max_eq_left (by linarith only [mul_nonneg (sub_nonneg.mpr (Arch.Fleet.rat_mono h)) (sub_nonneg.mpr (le_of_not_ge e))])]
    ring

theorem direct_eq (q : Weights) (v : Row ℚ) : direct q v = q.price v := by
  simp only [direct]
  split
  · next h =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    simp only [Ticks.top_eq,Ticks.exactAt_eq a,Ticks.exactAt_eq b]
  rfl

theorem charge_eq (p : Pair) (q : Weights) (y : Fast.Word) (i : Key) :
    charge p q y i = q.price ((p.rate y).get i) := by
  simp only [charge,direct_eq,roof_eq,Pair.rate,create,get_ofFn,entry]

theorem debit_eq (D : Key → Node) (e : Envelope) (p : Pair) (y : Fast.Word) (l : ℚ) :
    debit D e p y l = Delta.debit D e (p.rate y) l := by
  simp only [debit,charge_eq,Delta.debit,radial,Envelope.upper,List.map_map,Function.comp_def]

theorem retain_eq (D : Key → Node) (r : Rates) (g : Base) (p : Pair)
    (b : BandData) (l u : ℚ) :
    retain D r g p (Forge.sheets r g) (Outline.family D) b l u =
      retainAt D r g p b l u := by
  rw [retainAt,← Outline.retain_eq]
  simp only [retain,Outline.retain,debit_eq,Forge.debit_eq,sweepAt]

theorem stock_eq (x : Desk) (p : Pair) (ts : List Parcel) :
    stock x p ts = Directed.stock x p ts := by
  simp only [stock,retain_eq,Directed.stock]
  exact congrArg (fun f => List.map f _) (funext Outline.pack_eq)

theorem check_eq (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    check x a j n z b ss = Directed.check x a j n z b ss := by
  simp only [check,stock_eq,Directed.check]

end Breeze
end N18.Radial.TinyNative.Delta
