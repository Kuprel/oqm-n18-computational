import N18.Radial.ChartFirstPayRowsProof
import N18.Radial.ChartFirstShortSweepProof

namespace N18.Radial.Fast.PriceRows.Direct

open Refine

variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem apply_eq (Q : Bid n) : apply Q (table Q.prior) = PackedCost.apply Q := by
  funext D z m
  simp only [apply,quote_eq,update_eq,PackedCost.apply]

theorem certify_eq (Q : Bid n) : certify Q (table Q.prior) = PackedCost.certify Q := by
  funext D z m
  simp only [certify,quote_eq,update_eq,PackedCost.certify]

theorem upper_eq (Q : Bid n) (D : Board r k) (X : Field r k) :
    upper Q D X = PackedCost.upper Q D X := by
  rw [upper,apply_eq,PackedCost.upper]

theorem lower_eq (Q : Bid n) (D : Board r k) (X : Field r k) :
    lower Q D X = PackedCost.lower Q D X := by
  rw [lower,certify_eq,PackedCost.lower]

theorem atPoint_eq (dual : Bool) (D : Board (fun i => r i+1) (k+1))
    (U : Reserve) (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ)
    (gamma : Word) (f : ℤ → Bool) :
    atPoint dual D U dy I J M W c t P extra depth q gamma f =
      ShortProduct.Static.atPoint dual D U dy I J M W c t P extra depth q gamma f := by
  simp only [atPoint,ShortProduct.Static.atPoint,PackedCost.score,assign_eq,debit_eq]

end N18.Radial.Fast.PriceRows.Direct

namespace N18.Radial.Fast.PriceRows.Direct
variable {k : ℕ} {r : Fin 13 → ℕ}

open N18.Interpolation.LabelLaw.Ball.Chart

variable (D : Board r k) (I : Input) (M : Market) (s l q c : ℕ) (top : Bool)

def check (J : Edges.Store) (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let X := ShortProduct.fields D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top J
    if top then
      let B := upper ⟨T.prior,Word.encode (Pay.ratio T.gamma),true⟩ D X
      let V := B.prices M q
      decide (B.errors = 0) && Pay.fits s l T.gamma (due B V) && V.passes V
    else
      let B := lower ⟨T.prior,Word.encode (Pay.ratio 0),false⟩ D X
      decide (B.errors = 0) && T.prior.passes (M.actual B q)

theorem check_eq (J : Edges.Store) :
    check D I M s l q c top J = PackedCost.check D I M s l q c top J := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [check,PackedCost.check,ShortProduct.fields_eq,upper_eq,lower_eq,due_eq]

variable (G : Batch.Engine) (B : Series.Block)

def group (ps : List Test) :=
  let D := fresh (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (check D I M s l q c top J)

theorem group_eq (ps : List Test) :
    group s l q c top G B ps = edgeGroup s l q c top G B ps := by
  rw [← PackedCost.group_eq]
  simp only [group,check_eq,PackedCost.group]

theorem group_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : group s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  simp only [group,check_eq] at h
  exact PackedCost.group_ok _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PriceRows.Direct
