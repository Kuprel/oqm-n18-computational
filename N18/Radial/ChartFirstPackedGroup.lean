import N18.Radial.ChartFirstPackedEngine
import N18.Radial.ChartFirstPackedLedger
import N18.Radial.ChartFirstNarrow

namespace N18.Radial.Fast.PackedCost

variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem upper_eq (Q : Bid n) (D : Board r k) (X : Field r k) :
    upper Q D X = Limb.upper Q D X := by
  rw [upper,Limb.upper,apply_eq]

theorem certify_eq (Q : Bid n) : certify Q = Limb.certify Q := by
  funext D z m
  simp only [certify,Limb.certify,price_eq,Limb.price_eq,update_eq,Limb.update_eq]

theorem lower_eq (Q : Bid n) (D : Board r k) (X : Field r k) :
    lower Q D X = Limb.lower Q D X := by
  rw [lower,Limb.lower,certify_eq]

theorem atPoint_eq (dual : Bool) (D : Board (fun i => r i+1) (k+1))
    (U : Refine.Reserve) (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market)
    (W : Sheet 1) (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ)
    (gamma : Word) (f : ℤ → Bool) :
    atPoint dual D U dy I J M W c t P extra depth q gamma f =
      Refine.FixedTilt.atPoint dual D U dy I J M W c t P extra depth q gamma f := by
  simp only [atPoint,score,Refine.FixedTilt.atPoint,Refine.FixedTilt.score,assign_eq,cost_eq]

open N18.Interpolation.LabelLaw.Ball.Chart

variable (D : Board r k) (I : Input) (M : Market) (s l q c : ℕ) (top : Bool)

def check (J : Edges.Store) (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let X := Limb.prices D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top J
    if top then
      let B := upper ⟨T.prior,Word.encode (Pay.ratio T.gamma),true⟩ D X
      let V := B.prices M q
      decide (B.errors = 0) && Pay.fits s l T.gamma (due B V) && V.passes V
    else
      let B := lower ⟨T.prior,Word.encode (Pay.ratio 0),false⟩ D X
      decide (B.errors = 0) && T.prior.passes (M.actual B q)

theorem check_eq (J : Edges.Store) :
    check D I M s l q c top J = Limb.score D I M s l q c top J := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [check,Limb.score,upper_eq,lower_eq,due_eq]

variable (G : Batch.Engine) (B : Series.Block)

def group (ps : List Test) :=
  let D := fresh (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (check D I M s l q c top J)

theorem group_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : group s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  simp only [group,check_eq] at h
  exact Limb.group_ok _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PackedCost
