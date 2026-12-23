import N18.Radial.ChartCheckedNext
import N18.Radial.ChartFastShelfProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


open Edges (Store prices)

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input)
    (M : Market) (s l q c : ℕ) (top : Bool)

def edgeScore (J : Store) (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let X := prices D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top J
    if top then payOnce D X M T.prior s l q T.gamma
    else payLower D X M T.prior q

theorem edgeScore_eq (h : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source) :
    edgeScore D I M s l q c top (Edges.load (I.sweeps.get 0).source) =
      score D I M s l q c top := by
  funext p
  cases p with
  | mk t v =>
    cases v with
    | none => rfl
    | some T => simp only [edgeScore,score,Edges.price_eq D I _ _ _ h]

variable (G : Batch.Engine) (B : Series.Block)

def edgeGroup (ps : List Test) :=
  let D := fresh (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (edgeScore D I M s l q c top J)

theorem edgeGroup_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : edgeGroup s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  let I := fixedInput G B s
  have a : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source := by
    intro i
    simp only [I,fixedInput,quick_ok,gathered,cache_ok]
  unfold edgeGroup at h
  dsimp only at h
  rw [edgeScore_eq _ (fixedInput G B s) _ _ _ _ _ _ a] at h
  exact testGroup_ok _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast
