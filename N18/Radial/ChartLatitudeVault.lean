import N18.Radial.ChartLatitudeTill
import N18.Radial.ChartMidVaultProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.ReserveDepth
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box

def placed (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b _t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Vault.run (r:=L.rows) (c:=L.cols) T D (Base.vertical L) X
    (table g b.1) depth fuel R M ||
  Fast.Refine.Latitude.Vault.run (r:=L.rows) (c:=L.cols) T D (Base.vertical L) X
    (table g b.1) (depth+2) fuel R M

def placedTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let f := placed L D T (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.rooted D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def sealedPay (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    placedTest (First.Anisotropic.grid s w) B depth fuel

theorem sealedPay_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    sealedPay B s w depth fuel = direct B s w depth fuel := by
  have hs : ∀ (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1)),
      placed L D (Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D) = process L D := by
    intro L D
    funext g R i j M b t X
    simp only [placed,process,Fast.Refine.Latitude.Vault.run_eq]
  simp only [sealedPay,direct,placedTest,directTest,Fast.Refine.Panel.rooted_eq]
  rw [hs (First.Anisotropic.grid s w) (Fast.FixedRows.board (First.Anisotropic.grid s w))]
end Chart.Latitude.Cover.ReserveDepth

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def coursed (B : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Vault.run (r:=L.rows) (c:=L.cols) T D (Base.vertical L) X
    (table g b.1) depth fuel R M ||
  Fast.Refine.Latitude.Vault.run (r:=L.rows) (c:=L.cols) T D (Base.vertical L) X
    (table g b.1) (depth+2) fuel R M ||
  ReserveDepth.sealedPay (refineCell B b t) 9460 12600 8 fuel

def coursedTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let f := coursed B L D T (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.rooted D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def vaulted (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    coursedTest (First.Anisotropic.grid s w) B depth fuel

theorem vaulted_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    vaulted B s w depth fuel = valid B s w depth fuel := by
  rw [← speed_eq]
  have hs : ∀ (A : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1)),
      coursed A L D (Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D) = process A L D := by
    intro A L D
    funext g R i j M b t X
    simp only [coursed,process,backup,ReserveDepth.sealedPay_eq,Fast.Refine.Latitude.Vault.run_eq]
  simp only [vaulted,speed,coursedTest,fastTest,Fast.Refine.Panel.rooted_eq]
  rw [hs B (First.Anisotropic.grid s w) (Fast.FixedRows.board (First.Anisotropic.grid s w))]
end Chart.Latitude.Cover.Split
end
end N18.Interpolation.LabelLaw.Ball
