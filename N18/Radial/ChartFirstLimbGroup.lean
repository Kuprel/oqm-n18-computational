import N18.Radial.ChartFirstLimbShelf
import N18.Radial.ChartFirstLimbBids
import N18.Radial.ChartFastGroup

namespace N18.Radial.Fast.Limb

open N18.Interpolation.LabelLaw.Ball.Chart

theorem snapshot_eq (G : Geometry) (B : Triple Partials) (P : Partials) :
    snapshot G B P = Enclosure.mk P.v (G.grad B P) (G.hess B P) := by
  change Enclosure.mk _ _ (diagWith (precalc (G.hess B P)) (G.hess B P)) = _
  rw [precalc_ok]

theorem bound_eq (G : Geometry) (A : Triple Library) (S : Triple Edges.Shelf)
    (l : Lookup) (p : Edges.Request) : bound G A S l p = Edges.bound G A S l p := by
  simp only [bound,Edges.bound,snapshot_eq]

theorem value_eq (U : RowFrame) (J : Edges.Store) (y : Word) :
    value U J y = Edges.value U J y := by
  simp only [value,Edges.value,bound_eq]

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input)

theorem prices_eq (c t : Word) (top : Bool) (J : Edges.Store) :
    prices D I c t top J = Edges.prices D I c t top J := by
  simp only [prices,Edges.prices,value_eq]

variable (M : Market) (s l q c : ℕ) (top : Bool)

def score (J : Edges.Store) (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let X := prices D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top J
    if top then
      let B := upper ⟨T.prior,Word.encode (Pay.ratio T.gamma),true⟩ D X
      let V := B.prices M q
      decide (B.errors = 0) && Pay.fits s l T.gamma (due B V) && V.passes V
    else
      let B := lower ⟨T.prior,Word.encode (Pay.ratio 0),false⟩ D X
      decide (B.errors = 0) && T.prior.passes (M.actual B q)

theorem score_eq (h : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source) :
    score D I M s l q c top (Edges.load (I.sweeps.get 0).source) =
      Fast.score D I M s l q c top := by
  funext p
  have lt {n : ℕ} (P : Sheet (n+1)) (X : Field r k) :
      lower ⟨P,Word.encode (Pay.ratio 0),false⟩ D X = Fast.total D X P P 0 false :=
    lower_eq _ _ _ rfl
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [score,Fast.score,prices_eq,Edges.price_eq D I _ _ _ h,
      upper_eq,lt,payOnce,payLower,due_eq]

variable (G : Batch.Engine) (B : Series.Block)

def group (ps : List Test) :=
  let D := fresh (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (score D I M s l q c top J)

theorem group_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : group s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  let I := fixedInput G B s
  have a : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source := by
    intro i
    simp only [I,fixedInput,quick_ok,gathered,cache_ok]
  unfold group at h
  dsimp only at h
  rw [score_eq _ (fixedInput G B s) _ _ _ _ _ _ a] at h
  exact testGroup_ok _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.Limb
