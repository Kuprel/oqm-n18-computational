import N18.Radial.ChartFirstLockedProof
import N18.Radial.ChartFirstPackedRun

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Pool

variable (η : ℚ) (c s depth : ℕ) (extra : Bool) {r : Fin 13 → ℕ} {k : ℕ}
  (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Fast.Cache 13 Fast.Word)
  (I : Fast.Input) (J : Fast.Edges.Store) (M : Fast.Market)

def lockedAt (dual : Bool) (p : Fast.Test) :=
  match p.proof with
  | none => false
  | some T =>
    decide (p.t ≤ 1000000) &&
      Fast.Refine.Locked.atPoint dual D U dy I J M Dual.weights
        (Fast.Word.encode (Pay.ratio c)) (Fast.Word.encode (Pay.ratio p.t))
        T.prior extra depth 45000 (Fast.Word.encode (Pay.ratio T.gamma)) (fits s 13500 T.gamma η)

theorem lockedAt_eq (dual : Bool) :
    lockedAt η c s depth extra D U dy I J M dual =
      exactAt η c s depth extra D U dy I J M dual := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [lockedAt,exactAt,Fast.Refine.Locked.atPoint_eq]

def lockedPage (dual : Bool) (η : ℚ) (c : ℕ) (S : Fast.Cache 13 Fast.Sweep)
    (J : Fast.Edges.Store) (M : Fast.Market) (a : Page) :=
  let L := Lattice.design a.mesh
  let D := Fast.fresh L
  let I := Fast.Input.mk S (Fast.cache fun i => Fast.encodeSizes (zero.sizes L i))
  let U := allowance D
  let v := Base.vertical L
  decide (0 < a.mesh) &&
    a.entries.all fun e => lockedAt (r:=L.rows) (k:=L.cols)
      η c a.mesh e.depth e.extra D U v I J M dual e.test

def lockedTest (dual : Bool) (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ) (pages : List Page) :=
  let S := Fast.quick G B
  let J := Fast.Edges.load (S.get 0).source
  let M := Fast.formMarket (G.A c)
  decide (c ≤ 70000 ∧ Pay.resolution c ≤ G.d) && pages.all (lockedPage dual η c S J M)

theorem lockedTest_ok (dual : Bool) (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ)
    (ts : List ℕ) (pages : List Page) (e : covers ts pages = true)
    (h : lockedTest dual G B η c pages = true) : Pool.ForTilts G B η c ts := by
  have key : lockedPage dual = exactPage dual := by
    funext η c S J M a
    simp only [lockedPage,exactPage]
    refine congrArg (fun f : Entry → Bool => decide (0 < a.mesh) && a.entries.all f) ?_
    funext z
    exact congrFun (lockedAt_eq (r:=(Lattice.design a.mesh).rows)
      (k:=(Lattice.design a.mesh).cols) η c a.mesh z.depth z.extra _ _ _ _ _ _ dual) z.test
  simp only [lockedTest,key] at h
  exact exactTest_ok dual _ _ _ _ _ pages e h

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
