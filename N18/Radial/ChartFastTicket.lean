import N18.Radial.ChartFastPrepare

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


structure Ticket where
  levels : ℕ
  prior : Sheet (levels+1)
  gamma : ℕ

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input)
    (M : Market) (s l q c t : ℕ) (top : Bool) (T : Ticket)

def checkBid :=
  let X := costs D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio t)) top
  if top then
    let V := M.actual (total D X T.prior T.prior T.gamma true) q
    payUpper D X M T.prior V s l q T.gamma
  else payLower D X M T.prior q

variable (G : Batch.Engine) (B : Series.Block)

def entry :=
  let S := Fixed.Series.stride B
  let L := Lattice.design s
  Input.mk (gathered G B) (cache (fun i => encodeSizes (S.sizes L i)))

theorem entry_ok :
    entry s G B = data (Lattice.design s) (G.formula B) (Fixed.Series.stride B) := by
  simp only [entry,gathered_ok,data]

def atKey :=
  checkBid (board (Lattice.design s)) (entry s G B) (formMarket (G.A c)) s l q c t top T

def condition :=
  if top then Batch.Above (G.formula B) (Fixed.Series.stride B) G.A s l q c t
  else Batch.Below (G.formula B) (Fixed.Series.stride B) G.A s q c t

theorem atKey_ok (h : atKey s l q c t top T G B = true) :
    condition s l q c t top G B := by
  rw [atKey,entry_ok] at h
  cases top
  · exact payLower_ok T.prior s q (G.formula B) (Fixed.Series.stride B) G.A c t h
  · let X := field (Lattice.design s) (G.formula B) (Fixed.Series.stride B) c t true
    let V := (formMarket (G.A c)).actual
      (total (board (Lattice.design s)) X T.prior T.prior T.gamma true) q
    exact payUpper_ok T.prior V s l q T.gamma (G.formula B) (Fixed.Series.stride B) G.A c t h

end N18.Radial.Fast
