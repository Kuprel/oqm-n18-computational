import N18.Radial.ChartMidDispatchDual
import N18.Radial.ChartMidDispatchCertificate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Tandem
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

open Bookends (market)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def propose (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (F : Fast.Refine.Latitude.Forest.Trees L.rows)
    (coarse : Fast.Sheet 1) (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market × Fast.Market) (b _t : Chart.Latitude.Cover.Pair) (X : Base.Data L) :=
  let H := Chart.Latitude.Cover.table g b.1
  let q := Fast.Refine.Latitude.Streaming.combine
    (Fast.Refine.Latitude.Streaming.starter coarse R M.1)
    (Fast.Refine.Latitude.Streaming.starter coarse R M.2)
  let A := Fast.Refine.Latitude.Streaming.plan D T F (Base.vertical L) X H depth q
  decide (b.1 ≤ 60000 ∧ b.2 ≤ 60000) &&
    Fast.Refine.Latitude.Tandem.payPlan A R M.1 M.2 fuel

def test (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := propose L D T F (Fast.Refine.Latitude.Streaming.rough T F) (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.trellis D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def trellised (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    test (First.Anisotropic.grid s w) B depth fuel

theorem extract (q : ℕ) (hq : q = u.bias.1 ∨ q = u.bias.2) {L : Layout} (h : test L B depth fuel = true) (e : Chart.Series.Range u B) :
    q ≤ 60000 ∧ ∃ dep : ℕ,
      Fast.Refine.Latitude.Dispatch.ValidRule (r:=L.rows) (c:=L.cols)
        ⟨Fast.PriceRows.Layout.board L,sheet L B u,Base.vertical L,Fast.Word.zero,false,dep⟩
        (Chart.Latitude.Cover.table (slopes B) u.bias.1)
        (allowance (Fast.PriceRows.Layout.board L)) (quote (q,q)) := by
  let D := Fast.PriceRows.Layout.board L
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := propose L D T F (Fast.Refine.Latitude.Streaming.rough T F) (slopes B) (allowance D) depth fuel
  have heq : Fast.Refine.Panel.joint (P:=Fast.Market × Fast.Market) (Fast.FixedRows.board L) (input L B) =
      Fast.Refine.Panel.quick (Fast.FixedRows.board L) (input L B) := by
    simp only [input,Fast.Refine.Panel.joint_branch]
  simp only [test,Fast.Refine.Panel.trellis_eq,Fast.Refine.Panel.orchard_eq,heq] at h
  simp only [Fast.FixedRows.board_eq,Fast.FixedAngle.board_eq,
    Fast.Refine.Panel.quick_eq] at h
  have j := batch_ok L B B.c₀ B.cs B.t₀ B.ts market f e.2.1 e.2.2.1 h
  rcases u with ⟨φ,b,t⟩
  have he : φ = B.polar := e.1
  subst φ
  unfold f propose market at j
  simp only [Bool.and_eq_true,decide_eq_true_eq] at j
  change q = b.1 ∨ q = b.2 at hq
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

theorem lift (h : trellised B s w depth fuel = true) :
    Area.Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  simp only [trellised,Bool.and_eq_true,decide_eq_true_eq] at h
  exact DispatchCertificate.lift (s:=s) (w:=w) (B:=B)
    ⟨h.1.1.1,h.1.1.2,h.1.2,fun e q hq => extract q hq h.2 e⟩

end Chart.First.Inland.Tandem
end
end N18.Interpolation.LabelLaw.Ball
