import N18.Radial.ChartLatitudeMeridianSurge2
import N18.Radial.ChartMidMeridianHarborPack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.SurfPack
open SignedPack
open Tiny.Focus Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack RoutePack


open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Joint Joint.Signed
set_option maxHeartbeats 1400000


def trial (rows : Harbor.Sheet) (U : TinyNative.Cells) (bank : Mint.Board)
    (x y a b n : ℕ) (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  decide (y < 990000) && HarborPack.valid rows y a b n x ts &&
    SurgePack.fast U bank x y a b ts s ns

def trySplit (rows : Harbor.Sheet) (U : TinyNative.Cells) (bank : Mint.Board)
    (a b n : ℕ) (ns : List ℕ) : List ℕ → ℕ → ℕ → List Stamp → Bool
  | [], _, _, _ => false
  | s::ss, x, y, ts =>
    trial rows U bank x y a b n ts s ns ||
    (if ss.isEmpty then false else
      trySplit rows U bank a b n ns ss x (middle x ts) (ts.take (ts.length/2)) &&
      trySplit rows U bank a b n ns ss (middle x ts) y (ts.drop (ts.length/2)))

def chain (rows : Harbor.Sheet) (U : TinyNative.Cells) (bank : Mint.Board)
    (y a b n : ℕ) (ss ns : List ℕ) : ℕ → List Section → Bool
  | _, [] => false
  | x, u :: us => trySplit rows U bank a b n ns ss x u.stop u.ts &&
    (if us.isEmpty then decide (u.stop = y) else chain rows U bank y a b n ss ns u.stop us)

def adaptive (rows : Harbor.Sheet) (x y a b n : ℕ) (ss ns : List ℕ) (us : List Section) :=
  let U := matrix a b
  chain rows U.read (board U.read) y a b n ss ns x us

variable {x y a b n : ℕ} {ns ss : List ℕ} {ts : List Stamp} {rows : Harbor.Sheet}

theorem wholePiece (hv : ∀ q ∈ rows, Paid q)
    (h : trial rows (matrix a b).read (board (matrix a b).read) x y a b n ts s ns = true) :
    Latitude.Dawn.Done x y a b := by
  obtain ⟨t,hf⟩ := proofAt_eq (x:=x) (y:=y) (a:=a) (b:=b) (ts:=ts) (s:=s) (ns:=ns)
  simp only [trial,Bool.and_eq_true,SurgePack.fast_eq,hf] at h
  exact wholeRegion (P := patch x y a b) rfl (of_decide_eq_true h.1.1)
    h.2 (HarborPack.ready hv h.1.2)

theorem splitOk (hv : ∀ q ∈ rows, Paid q)
    (h : trySplit rows (matrix a b).read (board (matrix a b).read) a b n ns ss x y ts = true) :
    Latitude.Dawn.Done x y a b := by
  induction ss generalizing x y ts with
  | nil => simp [trySplit] at h
  | cons s ss ih =>
    rw [trySplit,Bool.or_eq_true] at h
    rcases h with h|h
    · exact wholePiece hv h
    split at h
    · contradiction
    rw [Bool.and_eq_true] at h
    exact Latitude.Dawn.above (b := middle x ts) (ih h.1) (ih h.2)

theorem adaptiveOk (hv : ∀ q ∈ rows, Paid q) (n : ℕ) (ss ns : List ℕ) (us : List Section)
    (h : adaptive rows x y a b n ss ns us = true) : Latitude.Dawn.Done x y a b := by
  unfold adaptive at h
  induction us generalizing x with
  | nil => simp [chain] at h
  | cons u us ih =>
    rw [chain,Bool.and_eq_true] at h
    obtain ⟨hc,h⟩ := h
    have p : Latitude.Dawn.Done x u.stop a b := splitOk hv hc
    split at h
    · rw [← of_decide_eq_true h]
      exact @p
    intro p₀ t E hp hq ht hr hu he
    exact Latitude.Dawn.above (b := u.stop) p (ih h) hp hq ht hr hu he

end Chart.First.Inland.SurfPack
end
end N18.Interpolation.LabelLaw.Ball
