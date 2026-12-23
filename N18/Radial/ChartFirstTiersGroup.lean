import N18.Radial.ChartFirstTiersPoint
import N18.Radial.ChartFirstSharedProof

namespace N18.Radial.Fast.PriceRows.Tiers

open Refine

variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem atPoint_eq (dual : Bool) (D : Board (fun i => r i+1) (k+1))
    (U : Reserve) (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ)
    (gamma : Word) (f : ℤ → Bool) :
    atPoint dual D U dy I J M W c t P extra depth q gamma f =
      Prepared.atPoint dual D U dy I J M W c t P extra depth q gamma f := by
  simp only [atPoint,Prepared.atPoint,Shared.collect_eq,prices_eq,actual_eq,Book.prices]

end N18.Radial.Fast.PriceRows.Tiers

namespace N18.Radial.Fast.PriceRows.Tiers

variable {k : ℕ} {r : Fin 13 → ℕ}

open N18.Interpolation.LabelLaw.Ball.Chart

variable (D : Board r k) (I : Input) (M : Market) (s l q c : ℕ) (top : Bool)

def check (J : Edges.Store) (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let X := ShortProduct.Target.fields D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top J
    if top then
      let B := Direct.upper ⟨T.prior,Word.encode (Pay.ratio T.gamma),true⟩ D X
      let V := actual M B.skeleton q
      decide (B.errors = 0) && Pay.fits s l T.gamma (due B V) && V.passes V
    else
      let B := Direct.lower ⟨T.prior,Word.encode (Pay.ratio 0),false⟩ D X
      decide (B.errors = 0) && T.prior.passes (actual M B q)

theorem check_eq (J : Edges.Store) :
    check D I M s l q c top J = Prepared.check D I M s l q c top J := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [check,Prepared.check,actual_eq,Pending.prices]

variable (G : Batch.Engine) (B : Series.Block)

def group (ps : List Test) :=
  let D := Layout.board (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (check D I M s l q c top J)

theorem group_eq (ps : List Test) :
    group s l q c top G B ps = edgeGroup s l q c top G B ps := by
  rw [← Prepared.group_eq]
  simp only [group,check_eq,Prepared.group]

theorem group_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : group s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  simp only [group,check_eq] at h
  exact Prepared.group_ok _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PriceRows.Tiers
