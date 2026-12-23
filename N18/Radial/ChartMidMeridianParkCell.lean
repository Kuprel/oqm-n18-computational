import N18.Radial.ChartMidMeridianParkPaidAt
import N18.Radial.ChartMidMeridianStrandPack
import N18.Radial.ChartMidMeridianShorePack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.ParkPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 300000
set_option maxRecDepth 8192


inductive Tree where
  | leaf (ts : List Stamp)
  | above (edge : ℕ) (low high : Tree)
  | across (edge : ℕ) (low high : Tree)

def fees : Tree → List Lantern.Tariff
  | .leaf ts => ts.map Stamp.tariff
  | .above _ l r => fees l ++ fees r
  | .across _ l r => fees l ++ fees r

def db (a b : ℕ) := matrix (RoutePack.patch 0 0 a b)

def runAt (rows : List FareRow) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan) (t : Joint.Shore.Boost)
    (n k : ℕ) (s : Store) : TinyNative.Cells → Mint.Board → ℕ → ℕ → ℕ → ℕ → Tree → Bool
  | U, bank, x, y, a, b, .leaf ts =>
    let R := RoutePack.patch x y a b
    decide (y < 990000) && within P R && LanternPack.valid rows y a b n x ts &&
      Joint.Park.finish bank U (Joint.frameOf R).baseFrame (First.Inland.Arch.books (Joint.frameOf P))
        d t.level k s (ts.map Stamp.tariff)
  | U, bank, x, y, a, b, .above z l r =>
    runAt rows P d t n k s U bank x z a b l &&
    runAt rows P d t n k s U bank z y a b r
  | _, _, x, y, a, b, .across z l r =>
    let V := db a z
    let W := db z b
    runAt rows P d t n k s V (board V) x y a z l &&
    runAt rows P d t n k s W (board W) x y z b r

def run (rows : List FareRow) (x y a b n j k : ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (ShorePack.far b j)
  let t := ShorePack.tune j
  let s := stage P d t (fees c)
  let U := db a b
  d.valid && runAt rows P d t n k s U (board U) x y a b c

def Off (ws : List Lantern.Tariff) := ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0

variable {P : PatchBox} {rows : List FareRow} {t : Joint.Shore.Boost}
  {x y a b n k : ℕ} {ss : List Fence} {W : Walk} {ws : List Lantern.Tariff}
  {ts : List Stamp}

theorem cell (hv : ∀ q ∈ rows, FareRow.valid q)
    (hd : (Joint.plan ss W).valid = true)
    (sub : fees (.leaf ts) ⊆ ws)
    (hc : runAt rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b (.leaf ts) = true) :
    Off (fees (.leaf ts)) ∧ (Off ws → Area.Done x y a b) := by
  simp only [runAt,Bool.and_eq_true] at hc
  have hf := LanternPack.ready hv hc.1.2
  refine ⟨hf.2,?_⟩
  intro off p u E hp h ht z m he
  have hi : u < 99/100 := by
    have e : (y:ℝ) < 990000 := by exact_mod_cast of_decide_eq_true hc.1.1.1
    have g := z.1.2
    unfold Mesh.rad at g
    linarith
  have trial : send P (RoutePack.patch x y a b) (Joint.plan ss W) t k (ts.map Stamp.tariff)
      (stage P (Joint.plan ss W) t ws) = true := by
    have me : matrix (RoutePack.patch x y a b) = db a b := rfl
    simp only [send,me]
    exact hc.2
  refine Joint.Park.proved (P := P) (R := RoutePack.patch x y a b) (ws := ws)
    (xs := ts.map Stamp.tariff) (ss := ss) (W := W) (tune := t) (n := k)
    trial hd hc.1.1.2 sub off hf hp h.2 ht hi ?_ ?_ he
  · simpa only [RoutePack.patch,Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using m
  simpa only [RoutePack.patch,Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using z.1

end Chart.First.Inland.ParkPack
end
end N18.Interpolation.LabelLaw.Ball
