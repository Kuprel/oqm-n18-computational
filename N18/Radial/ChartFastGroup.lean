import N18.Radial.ChartFastPayOnce

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input)
    (M : Market) (s l q c : ℕ) (top : Bool)

def score (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let X := costs D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top
    if top then payOnce D X M T.prior s l q T.gamma
    else payLower D X M T.prior q

theorem score_ok :
    score D I M s l q c top = accepts D I M s l q c top := by
  funext p
  cases p with
  | mk t v =>
    cases v with
    | none => rfl
    | some T => simp only [score,accepts,checkBid,payOnce_eq]

variable (G : Batch.Engine) (B : Series.Block)

def testGroup (ps : List Test) :=
  let D := fresh (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  ps.all (score D I M s l q c top)

theorem testGroup_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : testGroup s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  simp only [testGroup,score_ok] at h
  exact withTilts _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast
