import N18.Radial.ChartMidMeridianLanternRegion
import N18.Radial.ChartLatitudeMeridianRouteFast

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.LanternPack
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers Tiny.Focus Tiny.Focus.LatitudeBand.Grid


open RoutePack TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Chart.Tiny.Focus.Ledger
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


structure Stamp where
  stop : ℕ
  hints : ℕ
  price : ℕ

def Stamp.tariff (s : Stamp) := RoutePack.curve s.price

def checked (rows : List FareRow) (a b n x : ℕ) (s : Stamp) :=
  let A := Ledger.selected rows (decode (n+1) s.hints)
  checks (patch x s.stop a b) n (save n A).val s.tariff

def valid (rows : List FareRow) (y a b n : ℕ) : ℕ → List Stamp → Bool
  | _, [] => false
  | x, s :: rest => checked rows a b n x s &&
    (if rest.isEmpty then decide (s.stop = y) else valid rows y a b n s.stop rest)

def run (rows : List FareRow) (x y a b n : ℕ) (ts : List Stamp) (s k m : ℕ) :=
  valid rows y a b n x ts && Joint.Sharing.fly (patch x y a b)
    (upper s) (fun _ => lower s) (ts.map Stamp.tariff) k m

variable {rows : List FareRow} {x y a b n : ℕ} {s : Stamp}

theorem part (hv : ∀ q ∈ rows, FareRow.valid q)
    (h : checked rows a b n x s = true) :
    Joint.Sharing.Ready (patch x s.stop a b) [s.tariff] := by
  simp only [checked,save_eq] at h
  refine ⟨?_,?_⟩
  · intro T hT ht r hr hb
    exact ⟨_,List.mem_singleton_self _,
      (checked_rates hT ht h (fun i _ => Ledger.selected_valid hv _ i) hr hb).1⟩
  intro w hw i hi
  rw [List.mem_singleton.mp hw]
  rw [checks,Bool.and_eq_true] at h
  exact (of_decide_eq_true (List.all_eq_true.mp h.2 i (Current.axes_mem i))).2 hi

end Chart.First.Inland.LanternPack
end
end N18.Interpolation.LabelLaw.Ball
