import N18.Radial.ChartFirstLedgerProof

namespace N18.Radial.Fast.PriceRows.Rapid

open N18.Interpolation.LabelLaw.Ball.Chart

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (M : Market) (q : ℕ) (I : Input)
    (c fuel : ℕ) (J : Edges.Store)

def mend (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let H := ShortProduct.Ledger.fields D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) false J
    repair D H M q (Word.encode (Pay.ratio 0)) fuel T.prior

theorem mend_eq : mend D M q I c fuel J = Fast.mend D M q I c fuel J := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [mend,Fast.mend,ShortProduct.Ledger.fields_eq,repair_eq]

variable (s : ℕ) (G : Batch.Engine) (B : Series.Block)

def recover (ps : List Test) :=
  let D := Layout.board (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (mend D M q I c fuel J)

theorem recover_eq (ps : List Test) :
    recover q c fuel s G B ps = Fast.recover q c fuel s G B ps := by
  simp only [recover,Fast.recover,Layout.board_eq,mend_eq]

theorem recover_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : recover q c fuel s G B ps = true) : ForTilts s 0 q c false G B ts := by
  rw [recover_eq] at h
  exact Fast.recover_ok _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PriceRows.Rapid
