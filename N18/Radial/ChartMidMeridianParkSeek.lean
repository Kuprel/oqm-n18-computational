import N18.Radial.ChartMidMeridianParkFlow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.ParkPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192



def rise (t : Joint.Shore.Boost) (m : ℕ) : Joint.Shore.Boost :=
  { t with level := fun f => if f.l < 361/100000 then t.level f + m else t.level f }

def divide (ts : List Stamp) := ts.length / 2

def edgeAt (x : ℕ) (ts : List Stamp) :=
  ((ts.take (divide ts)).getLast?.map Stamp.stop).getD x

def seek (rows : List FareRow) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan)
    (t : Joint.Shore.Boost) (n k : ℕ) (s : Store) (U : TinyNative.Cells)
    (v : Mint.Board) (a b : ℕ) : List ℕ → ℕ → ℕ → List Stamp → Bool
  | [], _, _, _ => false
  | j :: js, x, y, ts =>
    pond rows P d (rise t (j%10)) n k s U v x y a b (.leaf ts) ||
      if js.isEmpty then false else
      if j < 10 then seek rows P d t n k s U v a b js x y ts else
      let z := edgeAt x ts
      seek rows P d t n k s U v a b js x z (ts.take (divide ts)) &&
      seek rows P d t n k s U v a b js z y (ts.drop (divide ts))

variable {P : PatchBox} {rows : List FareRow} {t : Joint.Shore.Boost}
  {x y a b n k : ℕ} {ss : List Fence} {W : Walk} {ws : List Lantern.Tariff}
  {ts : List Stamp}

theorem tested {j : ℕ} (hv : ∀ q ∈ rows, FareRow.valid q)
    (hd : (Joint.plan ss W).valid = true) (sub : ts.map Stamp.tariff ⊆ ws)
    (hc : pond rows P (Joint.plan ss W) (rise t j) n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b (.leaf ts) = true) :
    Off (ts.map Stamp.tariff) ∧ (Off ws → Area.Done x y a b) := by
  rw [pond_eq] at hc
  exact cell (t := rise t j) (P := P) (ts := ts) (n := n) (k := k) hv hd sub hc

theorem seek_ok (hv : ∀ q ∈ rows, FareRow.valid q)
    (hd : (Joint.plan ss W).valid = true) (sub : ts.map Stamp.tariff ⊆ ws) {js : List ℕ}
    (hc : seek rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) a b js x y ts = true) :
    Off (ts.map Stamp.tariff) ∧ (Off ws → Area.Done x y a b) := by
  induction js generalizing x y ts with
  | nil => simp [seek] at hc
  | cons j js ih =>
    rw [seek,Bool.or_eq_true] at hc
    rcases hc with h|h
    · exact tested hv hd sub h
    split at h
    · contradiction
    split at h
    · exact ih sub h
    rw [Bool.and_eq_true] at h
    have e : ts.map Stamp.tariff = (ts.take (divide ts)).map Stamp.tariff ++
        (ts.drop (divide ts)).map Stamp.tariff := by rw [← List.map_append,List.take_append_drop]
    rw [e] at sub ⊢
    have hl := ih (fun _ h => sub (List.mem_append_left _ h)) h.1
    have hr := ih (fun _ h => sub (List.mem_append_right _ h)) h.2
    exact ⟨both hl.1 hr.1,fun o => Area.above (hl.2 o) (hr.2 o)⟩

end Chart.First.Inland.ParkPack
end
end N18.Interpolation.LabelLaw.Ball
