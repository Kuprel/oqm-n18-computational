import N18.Radial.ChartFastFrameProof
import N18.Radial.ChartFastRowCosts

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


theorem rowCosts_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word) (top : Bool) :
    rowCosts D A b t top = costs D A b t top := by
  simp only [rowCosts,costs,freeze_eq]



variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input)
    (M : Market) (s l q c : ℕ) (top : Bool)

def rowScore (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let X := rowCosts D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top
    if top then payOnce D X M T.prior s l q T.gamma
    else payLower D X M T.prior q

theorem rowScore_ok :
    rowScore D I M s l q c top = accepts D I M s l q c top := by
  funext p
  cases p with
  | mk t v =>
    cases v with
    | none => rfl
    | some T => simp only [rowScore,accepts,checkBid,payOnce_eq,rowCosts_eq]

variable (G : Batch.Engine) (B : Series.Block)

def rowGroup (ps : List Test) :=
  let D := fresh (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  ps.all (rowScore D I M s l q c top)

theorem rowGroup_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : rowGroup s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  simp only [rowGroup,rowScore_ok] at h
  exact withTilts _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast
