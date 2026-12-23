import N18.Radial.ChartMidDispatchPatchPanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Weave
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel part n piece den : ℕ}

open Bookends (market)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Tandem (propose)

def test (L : Layout) (B : Chart.Series.Block) (depth fuel n den : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := propose L D T F (Fast.Refine.Latitude.Streaming.rough T F) (slopes B) (allowance D) depth fuel
  Turn.partition n den D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def trellised (B : Chart.Series.Block) (s w depth fuel n den : ℕ) :=
  decide (0 < s ∧ 0 < n ∧ 0 < den) && B.valid && Fixed.Series.limits B &&
    test (First.Anisotropic.grid s w) B depth fuel n den

theorem extract (q : ℕ) (hq : q = (Slices.Patch.market u.bias part n).1 ∨ q = (Slices.Patch.market u.bias part n).2) {L : Layout} (h : test L B depth fuel n den = true) (e : Chart.Series.Range u B) (hs : part < n) (hp : piece < den) :
    q ≤ 60000 ∧ ∃ dep : ℕ,
      Fast.Refine.Latitude.Dispatch.ValidRule (r:=L.rows) (c:=L.cols)
        ⟨Fast.board L,Slices.Patch.assembled L u ⟨part,n,piece,den⟩ (Fast.board L)
          (Fast.data L (Batch.innerEngine.formula B) (Fixed.Series.stride B)),Base.vertical L,Fast.Word.zero,false,dep⟩
        (Chart.Latitude.Cover.table (slopes B) (Slices.Patch.market u.bias part n).1)
        (allowance (Fast.board L)) (quote (q,q)) := by
  let D := Fast.board L
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := propose L D T F (Fast.Refine.Latitude.Streaming.rough T F) (slopes B) (allowance D) depth fuel
  have eq (i : Fin 13) : ((input L B).sweeps.get i).source =
      ((input L B).sweeps.get 0).source := by simp only [input,Fast.Branch.sweeps,Fast.cache_ok]
  unfold test at h
  rw [Turn.partition_eq _ _ _ _ _ _ _ _ _ _ _ _ eq] at h
  simp only [Fast.FixedRows.board_eq,Fast.FixedAngle.board_eq,
    Fast.PriceRows.Layout.board_eq,Fast.fresh_ok,input_eq] at h
  let I := Fast.data L (Batch.innerEngine.formula B) (Fixed.Series.stride B)
  let J := Fast.Edges.load (I.sweeps.get 0).source
  have j := Turn.pass D I J First.Anisotropic.code (check:=f)
    (prepare:=market) e.2.1 e.2.2.1 hs hp h
  unfold f propose market at j
  simp only [Bool.and_eq_true,decide_eq_true_eq] at j
  have hq' : q ≤ 60000 := by
    rcases hq with rfl|rfl
    · exact j.1.1
    · exact j.1.2
  refine ⟨hq',?_⟩
  exact Fast.Refine.Latitude.Tandem.plan_ok (r:=L.rows) (c:=L.cols)
      D (Base.vertical L) _ _ depth _ _ _ fuel _ j.2 _ (by
        rcases hq with rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr rfl)

end Chart.First.Inland.Weave
end
end N18.Interpolation.LabelLaw.Ball
