import N18.Radial.ChartFirstPrediction
import N18.Radial.ChartFirstCodec
import N18.Radial.ChartFirstComplete

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


def priceTest (t n γ : ℕ) (v : String) : Fast.Test :=
  ⟨t,(Packed.read n v).map (fun P => ⟨n,P,γ⟩)⟩

def expandTest (p : Fast.Test) : Fast.Test :=
  ⟨p.t,p.proof.map (fun T => ⟨T.levels,inflate T.prior,T.gamma⟩)⟩

variable (G : Engine) (B : Series.Block) (η : ℚ) (c s depth : ℕ) (extra : Bool)

def compactAt {r : Fin 13 → ℕ} {k : ℕ}
    (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Fast.Cache 13 Fast.Word)
    (I : Fast.Input) (J : Fast.Edges.Store) (M : Fast.Market) (p : Fast.Test) :=
  match p.proof with
  | none => false
  | some T =>
    decide (p.t ≤ 1000000) &&
    Predict.score D U dy I J M (Fast.Word.encode (Pay.ratio c)) (Fast.Word.encode (Pay.ratio p.t))
      T.prior extra depth 45000 (Fast.Word.encode (Pay.ratio T.gamma)) (fits s 13500 T.gamma η)

theorem compactAt_ok {r : Fin 13 → ℕ} {k : ℕ}
    (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Fast.Cache 13 Fast.Word)
    (I : Fast.Input) (J : Fast.Edges.Store) (M : Fast.Market) :
    compactAt η c s depth extra D U dy I J M =
      accept η c s depth extra D U dy I J M ∘ expandTest := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [Function.comp_apply,compactAt,accept,expandTest,Option.map_some,predict_score]
    rfl

def compact (ps : List Fast.Test) :=
  let L := Lattice.design s
  let D := Fast.fresh L
  let I := input G B L
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let M := Fast.formMarket (G.A c)
  let U := allowance D
  decide (0 < s ∧ c ≤ 70000 ∧ Pay.resolution c ≤ G.d) &&
    ps.all (compactAt (r:=L.rows) (k:=L.cols) η c s depth extra D U (Base.vertical L) I J M)

theorem compact_ok (ts : List ℕ) (v : List Fast.Test) (e : v.map Fast.Test.t = ts)
    (h : compact G B η c s depth extra v = true) : ForTilts G B η c ts := by
  refine withTilts (s:=s) (depth:=depth) (extra:=extra) (v.map expandTest) ?_ ?_
  · rw [List.map_map]
    exact e
  · simp only [group,List.all_map]
    simp only [compact] at h
    erw [compactAt_ok (r:=(Lattice.design s).rows) (k:=(Lattice.design s).cols)] at h
    exact h

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
