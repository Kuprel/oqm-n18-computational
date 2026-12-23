import N18.Radial.ChartFirstInlandPairedSolver
import N18.Radial.ChartFirstInlandTwinRows
import N18.Radial.ChartFirstBranchCatalog

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Shared
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Inland.Arch (window)

open N18.Radial.TinyNative.Delta.Quick

open N18.Interpolation.LabelLaw.Ball.Offers

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

open Tiny (Circle)

def evalB (C : Circle) (p : N18.Interpolation.LabelLaw.Ball.Data) : TinyNative.Slopes :=
  if C.straight then
    ⟨Fast.Branch.table (C.quotient p.R),Fast.Branch.table (C.quotient p.V),
      Fast.Branch.table (Power.sub p.V (C.quotient p.U))⟩
  else
    ⟨Fast.Branch.table (C.quotient p.K), Fast.Branch.table (C.quotient p.L),Fast.Branch.table []⟩


def bookB (p : N18.Interpolation.LabelLaw.Ball.Data) : TinyNative.Book :=
  ⟨evalB .axis p,evalB .zero p,evalB .half p,evalB .outer p⟩

theorem evalB_eq (C : Circle) (p : N18.Interpolation.LabelLaw.Ball.Data) :
    evalB C p = Native.evaluate C p := by
  simp only [evalB,Native.evaluate,Fast.Branch.table_eq]

theorem bookB_eq (p : N18.Interpolation.LabelLaw.Ball.Data) :
    bookB p = Native.book p := by simp only [bookB,evalB_eq,Native.book]

def books (v : Tiny.Arch.Range) : TinyNative.Delta.Rates :=
  ⟨bookB (if v.pole then Records.polar else Records.low),bookB Records.high,TinyNative.encode (50/3)⟩

theorem books_eq (v : Tiny.Arch.Range) : books v = Inland.Arch.books v := by
  simp only [books,bookB_eq,Inland.Arch.books]

structure Input where
  low : List TinyNative.Patch
  high : List TinyNative.Patch
  rates : TinyNative.Delta.Rates
  rows : PairedRates.Bundle

def prepare (polar : Bool) : Input :=
  let d := TinyNative.stash (TinyNative.stash Native.table).val
  let base := lowPairs.map (Tiny.Pole.Native.entry true)
  let top := highPairs.map (Tiny.Pole.Native.entry false)
  let rates := books ((window 0 0 polar).slab 0 0)
  ⟨base.map (TinyNative.Entry.patch d.val),top.map (TinyNative.Entry.patch d.val),
    rates,PairedRates.prepare rates⟩

def ready (A : Input) (C : Belt) :=
  TinyNative.Twin.pair (TinyNative.Twin.store A.low A.high (C.l/(3/50)) (C.u/(3/50)))

private theorem pair_eq {x y : Paired.Bounds}
    (h₁ : x.full = y.full) (h₂ : x.low = y.low) (h₃ : x.high = y.high) :
    x = y := by
  cases x
  cases y
  simp_all

theorem ready_eq (m : Bool) (C : Belt) :
    ready (prepare m) C = HalfPair.split C := by
  apply pair_eq
  · simp only [ready,prepare,TinyNative.Twin.orbit,HalfPair.split,TinyNative.Thin.arc_eq,
      TinyNative.Thin.orbitHull]
  · simp only [ready,prepare,TinyNative.Twin.low,HalfPair.split,TinyNative.Thin.arc_eq]
  · simp only [ready,prepare,TinyNative.Twin.high,HalfPair.split,TinyNative.Thin.arc_eq]

def install (A : Input) (C : Belt) (m : TinyNative.Index (TinyNative.Index ℚ)) :=
  let v := C.slab 0 0
  Desk.mk (TinyNative.stash Native.table).val m.read (TinyNative.stash Tiny.Pole.tariff).val
    (TinyNative.stash Tiny.Wing.capacity).val v.baseFrame A.rates (corridors fun _ => [])

theorem install_eq (m : Bool) (i j : ℕ) (k : TinyNative.Index (TinyNative.Index ℚ)) :
    install (prepare m) (window i j m) k = Propel.install (window i j m) k := by
  simp only [install,prepare,books_eq,Propel.install]
  all_goals rfl

theorem rows_eq (m : Bool) (i j : ℕ) (k : TinyNative.Index (TinyNative.Index ℚ)) :
    (prepare m).rows = PairedRates.prepare (Propel.install (window i j m) k).rates := by
  simp only [prepare,books_eq,Propel.install]
  all_goals rfl

def trial (S : Input) (i j a b : ℕ) (polar : Bool) (qs : List Adaptive.Trial) :=
  let C := window i j polar
  let r := ready S C
  let x := install S C r.full
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    PairedSolver.scan S.rows C x (Sole.dummy x r.low.read) (Sole.dummy x r.high.read)
      (1000000-(a:ℚ)) (1000000-(b:ℚ)) qs

theorem trial_eq (i j a b : ℕ) (m : Bool) (qs : List Adaptive.Trial) :
    trial (prepare m) i j a b m qs = PairedSolver.fast i j a b m qs := by
  simp only [trial,ready_eq,install_eq,PairedSolver.fast]
  all_goals rw [rows_eq m i j (HalfPair.split (window i j m)).full]


end Chart.First.Inland.Shared
end
end N18.Interpolation.LabelLaw.Ball
