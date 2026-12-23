import N18.Radial.ChartTinyDeltaCurrentLevel

namespace N18.Radial.TinyNative.Delta


namespace Current
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_eq get_ofFn)
open Arch.Fleet (radix_q rat_mono)

theorem choose_eq (U : Cells) (v : Values) (ps : List Vane.Pane) (b : Bool) :
    let d := base U ps
    choose d (grid d U) v (ps.map (slice d)) b = Directed.choose U v ps b := by
  simp only [choose,Directed.choose,quote_eq]

theorem prepare_eq (U : Cells) (v : Values) (ps : List Vane.Pane) :
    prepare U v ps = Directed.prepare U v ps := by
  simp only [prepare,Directed.prepare,show common (numbers U ps) = base U ps from rfl,choose_eq]

theorem prepay_eq (x : Wind) (ts : List Parcel) :
    prepay x ts = Directed.prepay x ts := by
  simp only [prepay,prepare_eq,Directed.prepay]

theorem check_eq (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    check x a j n z b ss = Directed.check x a j n z b ss := by
  rw [← Breeze.check_eq]
  simp only [check,prepay_eq,Breeze.check]

end Current
end N18.Radial.TinyNative.Delta
