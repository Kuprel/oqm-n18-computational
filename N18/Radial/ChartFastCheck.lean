import N18.Radial.ChartFastMarketProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {n : ℕ}

def propose (P V : Sheet (n+1)) (γ : ℕ) (b : Bool) : Batch.Quote :=
  ⟨n,P.see,V.see,γ,b⟩

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (X : Field r k)
  (M : Market) (P V : Sheet (n+1)) (s l q γ : ℕ)

def total (b : Bool) :=
  let Q : Bid n := ⟨P,Word.encode (Pay.ratio γ),b⟩
  Q.tally V D X

def payLower :=
  let B := total D X P P 0 false
  decide (B.errors = 0) && P.passes (M.actual B q)

def payUpper :=
  let B := total D X P V γ true
  decide (B.errors = 0) && Pay.fits s l γ B.gross && V.passes (M.actual B q)

variable (L : Lattice.Layout) (F : Fixed.Series.Formula) (S : Fixed.Series.Stride)
  (A : ℕ → Fixed.ArrayK) (c t : ℕ)

theorem total_ok (b : Bool) :
    (total (board L) (field L F S c t b) P V γ b).see =
    (propose P V γ b).count L (net L F S c t b) :=
  counts L F S c t b (propose P V γ b)

theorem payLower_ok (h : payLower (board (Lattice.design s))
    (field (Lattice.design s) F S c t false) (formMarket (A c)) P q = true) :
    Batch.Below F S A s q c t := by
  refine ⟨propose P P 0 false,?_⟩
  rw [Batch.Quote.bottom]
  change ((true && decide
      (((propose P P 0 false).count (Lattice.design s) (net (Lattice.design s) F S c t false)).errors = 0)) &&
      ((propose P P 0 false).count (Lattice.design s) (net (Lattice.design s) F S c t false)).passes
        (A c) q P.see) = true
  rw [← total_ok,Bool.true_and]
  simp only [payLower,market_test] at h
  exact h

theorem payUpper_ok (h : payUpper (board (Lattice.design s))
    (field (Lattice.design s) F S c t true) (formMarket (A c)) P V s l q γ = true) :
    Batch.Above F S A s l q c t := by
  refine ⟨propose P V γ true,?_⟩
  rw [Batch.Quote.top]
  let B := (propose P V γ true).count (Lattice.design s) (net (Lattice.design s) F S c t true)
  change ((true && decide (B.errors = 0)) && Pay.fits s l γ B.gross && B.passes (A c) q V.see) = true
  unfold B
  rw [← total_ok,Bool.true_and]
  simp only [payUpper,market_test] at h
  exact h

end N18.Radial.Fast
