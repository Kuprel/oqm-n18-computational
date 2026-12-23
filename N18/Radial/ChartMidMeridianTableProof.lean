import N18.Radial.ChartMidMeridianRound

namespace N18.Radial.TinyNative.Delta.Meridian.Table
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem row_eq (A : MeanPanel) (k : Key) (b : Bool) :
    row (Envelope.height A.pane.e.caps k * Shifted.side A.pane.y b) A.angle
      (Vector.ofFn (shape A.pane.e.weights)) A.full =
      Meter.row A k b := by
  simp only [row,ceilPair_eq,ceilTriple_eq,get_ofFn,Meter.row,Meter.charge,Shifted.height,Shifted.mean,Shifted.radial]

theorem datum_eq (A : MeanPanel) (k : Key) :
    datum A (Vector.ofFn (shape A.pane.e.weights))
      (Shifted.side A.pane.y true) (Shifted.side A.pane.y false) k = Meter.datum A k := by
  simp only [datum,row_eq,Meter.datum]

theorem fill_eq (A : MeanPanel) : fill A = Meter.fill A := by
  simp only [fill,datum_eq,rate,fee,Outline.scaled_eq,Meter.fill,Meter.rate,Meter.fee,Quick.up]

end N18.Radial.TinyNative.Delta.Meridian.Table
