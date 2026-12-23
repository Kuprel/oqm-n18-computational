import N18.Radial.ChartLatitudeFastBill
import N18.Radial.ChartLatitudeMeridianWhorl

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.NativeBill
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers Tiny.Focus Tiny.Focus.LatitudeBand.Grid


open RoutePack TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Chart.Tiny.Focus.Ledger
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000



open LanternPack

open HarborPack
set_option maxHeartbeats 2400000

def row (s : Meter.Slip) : FastBill.Row :=
  ⟨s.span.right,s.low,s.high⟩

def bd (s : Harbor.Bounds) : FastBill.Bounds := ⟨s.low,s.high⟩

def win (s : Harbor.Window) : FastBill.Window := ⟨s.left,s.right,s.low,s.high⟩

theorem costs_eq (z : Harbor.Window) (b : Bool) (i : Axis) (l : ℚ) (ss : Harbor.Sheet) :
    FastBill.costs (win z) b i l (ss.map row) = bd (Harbor.costs z b i l ss) := by
  induction ss generalizing l with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons, FastBill.costs, Harbor.costs]
    simp only [ih]
    rfl

def memo (a : Harbor.Invoice) : FastBill.Memo :=
  ⟨a.segment.l,a.segment.d,a.segment.e,a.sheet.map row,row a.low,row a.high⟩

def box (P : PatchBox) : FastBill.Box := ⟨P.lo,P.hi,P.small,P.large⟩

theorem ask_eq (P : PatchBox) (a : Harbor.Invoice) (b : Bool) (i : Axis) :
    FastBill.ask (box P) (memo a) b i = Harbor.ask P a b i := by
  let z := Harbor.window a.segment (Harbor.rate a.low b i) (Harbor.rate a.high b i)
  change FastBill.cap (box P) (win z)
    (FastBill.costs (win z) b i a.segment.l (a.sheet.map row)) = _
  rw [costs_eq]
  rfl

theorem total_eq (P : PatchBox) (a : Harbor.Invoice) :
    FastBill.total (box P) (memo a) = Harbor.total P a := by
  funext i
  simp only [FastBill.total, Harbor.total, ask_eq]
  rfl

def verify (P : PatchBox) (a : Harbor.Invoice) (w : Axis → ℚ) :=
  Harbor.validFor P a && FastBill.test (box P) (memo a) w

theorem verify_eq : verify = Harbor.verify := by
  funext P a w
  simp only [verify, FastBill.test, total_eq]
  rfl

def reached (ss : Harbor.Sheet) (j k : ℕ) (P : PatchBox) (w : Axis → ℚ) :=
  match ss[0]?, ss[j]?, ss[k]?, ss.getLast?, ss[j/2]?, ss[(k+ss.length-1)/2]? with
  | some u, some v, some a, some b, some p, some q =>
      verify P ⟨ss,⟨u.span.left,v.span.right,a.span.left,b.span.right⟩,p,q⟩ w
  | _, _, _, _, _, _ => false

def checked (rows : Harbor.Sheet) (a b _n x : ℕ) (s : Stamp) :=
  reached (select rows s.hints) (card s.hints 1 - card s.hints 0)
    (card s.hints 2 - card s.hints 0) (patch x s.stop a b) s.tariff

def valid (rows : Harbor.Sheet) (y a b n : ℕ) : ℕ → List Stamp → Bool
  | _, [] => false
  | x, s :: rest => checked rows a b n x s &&
    (if rest.isEmpty then decide (s.stop = y) else valid rows y a b n s.stop rest)

theorem reached_eq : reached = HarborPack.reached := by
  funext ss j k P w
  simp only [reached, HarborPack.reached, verify_eq]
  rfl

theorem checked_eq : checked = HarborPack.checked := by
  funext rows a b n x s
  simp only [checked, HarborPack.checked, reached_eq]

theorem valid_eq : valid = HarborPack.valid := by
  funext rows y a b n x ts
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    simp only [valid,HarborPack.valid,checked_eq,ih]

end Chart.First.Inland.NativeBill
end
end N18.Interpolation.LabelLaw.Ball
