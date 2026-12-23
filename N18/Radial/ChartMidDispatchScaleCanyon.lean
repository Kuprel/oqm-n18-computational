import N18.Radial.ChartMidDispatchFlowPanel
import N18.Radial.ChartMidDispatchScaleSeries
import N18.Radial.ChartMidDispatchPeakGround

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Canyon
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel part n piece den : ℕ}

open Bookends (market)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def slopes (B : Chart.Series.Block) := Peak.innerSlopes (B.c₀,B.c₁) (B.t₀,B.t₁) B.polar

structure Recipe where
  rules : Fast.Refine.Latitude.Reach.Rules
  cut : ℕ
  extra : ℤ

def propose (z : Recipe) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (F : Fast.Refine.Latitude.Forest.Trees L.rows)
    (coarse : Fast.Sheet 1) (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market × Fast.Market) (b : Chart.Latitude.Cover.Pair) (prior : Option Fast.Refine.Latitude.Scale.Pilot) (X : Base.Data L) :=
  let H := Peak.table g b.1
  let q := Fast.Refine.Latitude.Streaming.combine
    (Fast.Refine.Latitude.Streaming.starter coarse R M.1)
    (Fast.Refine.Latitude.Streaming.starter coarse R M.2)
  let Z : Fast.Refine.Test L.rows L.cols := ⟨D,X,Base.vertical L,Fast.Word.zero,false,depth⟩
  let A := Fast.Refine.Latitude.Reach.collect z.rules (Fast.PriceRows.table q) T F Z H
  Fast.Refine.Latitude.Scale.solve q R M.1 M.2 A fuel z.cut z.extra prior



variable {z : Recipe}

def test (z : Recipe) (L : Layout) (B : Chart.Series.Block) (depth fuel n den : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let g := propose z L D T F (Fast.Refine.Latitude.Streaming.rough T F) (slopes B) (allowance D) depth fuel
  let f := fun M (b _t : Chart.Latitude.Cover.Pair) X Y =>
    decide (b.1 ≤ 60000 ∧ b.2 ≤ 60000) &&
    Fast.Refine.Latitude.Scale.series (fun prior k => g M b prior (Turn.chord k den X Y)) none (List.range den)
  Turn.Ribbons.partition n D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def trellised (z : Recipe) (B : Chart.Series.Block) (s w depth fuel n den : ℕ) :=
  decide (0 < s ∧ 0 < n ∧ 0 < den) && B.valid && Fixed.Series.limits B &&
    test z (First.Anisotropic.grid s w) B depth fuel n den

theorem extract (q : ℕ) (hq : q = (Slices.Patch.market u.bias part n).1 ∨ q = (Slices.Patch.market u.bias part n).2) {L : Layout} (h : test z L B depth fuel n den = true) (e : Chart.Series.Range u B) (hs : part < n) (hp : piece < den) :
    q ≤ 60000 ∧
      Fast.Refine.Latitude.Reach.ValidRule (r:=L.rows) (c:=L.cols)
        ⟨Fast.board L,Slices.Patch.assembled L u ⟨part,n,piece,den⟩ (Fast.board L)
          (Fast.data L (Batch.innerEngine.formula B) (Fixed.Series.stride B)),Base.vertical L,Fast.Word.zero,false,depth⟩
        (Peak.table (slopes B) (Slices.Patch.market u.bias part n).1)
        (allowance (Fast.board L)) (quote (q,q)) := by
  let D := Fast.board L
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let g := propose z L D T F (Fast.Refine.Latitude.Streaming.rough T F) (slopes B) (allowance D) depth fuel
  let f := fun M (b _t : Chart.Latitude.Cover.Pair) X Y =>
    decide (b.1 ≤ 60000 ∧ b.2 ≤ 60000) &&
    Fast.Refine.Latitude.Scale.series (fun prior k => g M b prior (Turn.chord k den X Y)) none (List.range den)
  have eq (i : Fin 13) : ((input L B).sweeps.get i).source =
      ((input L B).sweeps.get 0).source := by simp only [input,Fast.Branch.sweeps,Fast.cache_ok]
  unfold test at h
  rw [Turn.Ribbons.partition_eq _ _ _ _ _ _ _ _ _ _ _ eq] at h
  simp only [Fast.FixedRows.board_eq,Fast.FixedAngle.board_eq,
    Fast.PriceRows.Layout.board_eq,Fast.fresh_ok,input_eq] at h
  let I := Fast.data L (Batch.innerEngine.formula B) (Fixed.Series.stride B)
  let J := Fast.Edges.load (I.sweeps.get 0).source
  have j := Turn.Ribbons.pass D I J First.Anisotropic.code (check:=f)
    (prepare:=market) e.2.1 e.2.2.1 hs h
  unfold f at j
  simp only [Bool.and_eq_true,decide_eq_true_eq] at j
  have hq' : q ≤ 60000 := by
    rcases hq with rfl|rfl
    · exact j.1.1
    · exact j.1.2
  refine ⟨hq',?_⟩
  obtain ⟨prior,v,hh⟩ := Fast.Refine.Latitude.Scale.included _ _ _ j.2 piece (List.mem_range.mpr hp)
  unfold g propose market at hh
  exact Fast.Refine.Latitude.Scale.certified (r:=L.rows) (c:=L.cols) z.rules
      D (Base.vertical L) _ _ depth (depth+2) (by omega) _ _ _ fuel _ z.cut z.extra prior v _ (by
        rcases hq with rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr rfl) hh

end Chart.First.Inland.Canyon
end
end N18.Interpolation.LabelLaw.Ball
