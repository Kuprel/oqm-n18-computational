import N18.Radial.ChartFirstFixedProof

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

def narrowAt (dual : Bool) (p : Fast.Test) :=
  match p.proof with
  | none => false
  | some T =>
    decide (p.t ≤ 1000000) &&
      FixedTilt.atPoint dual D U dy I J M Dual.weights
        (Fast.Word.encode (Pay.ratio c)) (Fast.Word.encode (Pay.ratio p.t))
        T.prior extra depth 45000 (Fast.Word.encode (Pay.ratio T.gamma)) (fits s 13500 T.gamma η)

theorem narrowAt_plain :
    narrowAt η c s depth extra D U dy I J M false =
      quickAt η c s depth extra D U dy I J M := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [narrowAt,quickAt,FixedTilt.plain_eq]

theorem narrowAt_dual :
    narrowAt η c s depth extra D U dy I J M true =
      Dual.capAt η c s depth extra D U dy I J M := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [narrowAt,Dual.capAt,FixedTilt.cap_eq]

def narrowPage (dual : Bool) (η : ℚ) (c : ℕ) (S : Fast.Cache 13 Fast.Sweep)
    (J : Fast.Edges.Store) (M : Fast.Market) (a : Page) :=
  let L := Lattice.design a.mesh
  let D := Fast.fresh L
  let I := Fast.Input.mk S (Fast.cache fun i => Fast.encodeSizes (zero.sizes L i))
  let U := allowance D
  let v := Base.vertical L
  decide (0 < a.mesh) &&
    a.entries.all fun e => narrowAt (r:=L.rows) (k:=L.cols)
      η c a.mesh e.depth e.extra D U v I J M dual e.test

def narrow (dual : Bool) (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ) (pages : List Page) :=
  let S := Fast.quick G B
  let J := Fast.Edges.load (S.get 0).source
  let M := Fast.formMarket (G.A c)
  decide (c ≤ 70000 ∧ Pay.resolution c ≤ G.d) && pages.all (narrowPage dual η c S J M)

theorem narrow_ok (dual : Bool) (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ)
    (ts : List ℕ) (pages : List Page) (e : covers ts pages = true)
    (h : narrow dual G B η c pages = true) : Pool.ForTilts G B η c ts := by
  cases dual
  · apply adaptive_ok _ _ _ _ _ pages e
    have key : narrowPage false = pageAt := by
      funext η c S J M a
      simp only [narrowPage,pageAt]
      refine congrArg (fun f : Entry → Bool => decide (0 < a.mesh) && a.entries.all f) ?_
      funext z
      exact congrFun (narrowAt_plain (r:=(Lattice.design a.mesh).rows)
        (k:=(Lattice.design a.mesh).cols) η c a.mesh z.depth z.extra _ _ _ _ _ _) z.test
    simp only [narrow,key] at h
    exact h
  · apply Dual.polar_ok _ _ _ _ _ pages e
    have key : narrowPage true = Dual.capPage := by
      funext η c S J M a
      simp only [narrowPage,Dual.capPage]
      refine congrArg (fun f : Entry → Bool => decide (0 < a.mesh) && a.entries.all f) ?_
      funext z
      exact congrFun (narrowAt_dual (r:=(Lattice.design a.mesh).rows)
        (k:=(Lattice.design a.mesh).cols) η c a.mesh z.depth z.extra _ _ _ _ _ _) z.test
    simp only [narrow,key] at h
    exact h

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
