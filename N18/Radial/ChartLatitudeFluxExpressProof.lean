import N18.Radial.ChartLatitudeFluxExpress
import N18.Radial.ChartMidMeridianRound
import N18.Radial.ChartMidOutlineHat

namespace N18.Radial.TinyNative.Delta.Shifted.Express
open Quick N18.Radial.Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn stash_eq)

theorem piece_eq (P : Vane.Pane) (q : ℚ) :
    piece P (Vector.ofFn (shape P.e.weights)) q = Credit.payKey P q := by
  funext v k
  simp only [piece,Meridian.Table.ceilTriple_eq,get_ofFn,Credit.payKey,
    Credit.portion,height,mul_comm q]

theorem charge_eq (v : Meter.Grid) (P : Vane.Pane) (q : ℚ) :
    charge v P q = Credit.collect v P q := by
  rw [charge,piece_eq,Credit.collect]

theorem panel_eq (D : Key → Node) (s b : Bool) (p : Position) :
    panel (Outline.line (Outline.family D) s b) p = rectangle D s b p := by
  simp only [panel,Outline.line_eq,Outline.sample_eq,rectangle,stash_eq,make,Delta.collect]

theorem add_eq (D : Key → Node) (s : Stream.Slice) (z : Stream.Face)
    (h : ¬(z.k.root = 0 ∧ z.pos = false)) :
    let r := origin s z
    add s z (Outline.line (Outline.family D) z.k.straight z.g)
      r r.normal (s.h.prod r) (s.w.prod r) (2^s.n) = Credit.post D s z := by
  funext v a
  simp only [add,charge_eq,panel_eq,Credit.post,Credit.location,Credit.motion,
    h,if_false,capture,BandData.shift,origin]
  split <;> simp_all only [ite_true,ite_false]

theorem face_eq (D : Key → Node) (s : Stream.Slice) :
    face (Outline.family D) s (arcRow s.n) =
      fun v z => (arcRow s.n).foldl (Credit.post D s z) v := by
  funext v z
  by_cases h : z.k.root = 0 ∧ z.pos = false
  · rw [face,if_pos h]
    have hp : Credit.post D s z = fun a _ => a := by
      funext a t
      simp only [Credit.post,Credit.motion,if_pos h,if_true]
    rw [hp]
    generalize arcRow s.n = xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  · rw [face,if_neg h]
    exact congrArg (fun f => (arcRow s.n).foldl f v) (add_eq D s z h)

theorem compute_eq (D : Key → Node) (s : Stream.Slice) :
    compute D s = Credit.compute D s := by
  rw [compute,face_eq,Credit.compute]

end N18.Radial.TinyNative.Delta.Shifted.Express
