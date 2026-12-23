import N18.Radial.ChartFirstJetPricing
import N18.Radial.ChartFirstBranchCatalog

namespace N18.Radial.Fast.PriceRows.Strips

open N18.Interpolation.LabelLaw.Ball.Chart

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (M : Market) (q : ℕ)
variable (I : Input) (s l c : ℕ) (top : Bool)

def check (J : Edges.Store) (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let H := ShortProduct.JetCache.fields D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top J
    if top then Rapid.settle D H M q (Word.encode (Pay.ratio T.gamma)) T.prior (Pay.fits s l T.gamma)
    else Rapid.repair D H M q (Word.encode (Pay.ratio 0)) 0 T.prior

theorem check_eq (J : Edges.Store) :
    check D M q I s l c top J = Motion.check D I M s l q c top J := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [check,Motion.check,ShortProduct.JetCache.fields_eq,
      ShortProduct.RouteCache.fields_eq,ShortProduct.Fused.fields_eq,Rapid.settle,Rapid.repair,Rapid.invoice]

variable (G : Batch.Engine) (B : Series.Block)

def group (s l q c : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block) (ps : List Test) :=
  let D := FixedAngle.board (Lattice.design s)
  let I := Branch.input G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (check D M q I s l c top J)

theorem group_eq (ps : List Test) :
    group s l q c top G B ps = edgeGroup s l q c top G B ps := by
  rw [← Motion.group_eq]
  simp only [group,Branch.input_eq,FixedAngle.board_eq,check_eq,Motion.group]

theorem group_ok (s l q c : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block)
    (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : group s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  simp only [group,Branch.input_eq,FixedAngle.board_eq,check_eq] at h
  exact Motion.group_ok _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PriceRows.Strips

namespace N18.Radial.Fast.PriceRows.Strips

open N18.Interpolation.LabelLaw.Ball.Chart

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (M : Market) (q : ℕ) (I : Input)
    (c fuel : ℕ) (J : Edges.Store)


def mend (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let H := ShortProduct.JetCache.fields D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) false J
    Rapid.repair D H M q (Word.encode (Pay.ratio 0)) fuel T.prior

theorem mend_eq : mend D M q I c fuel J = Fast.mend D M q I c fuel J := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [mend,Fast.mend,ShortProduct.JetCache.fields_eq,
      ShortProduct.RouteCache.fields_eq,ShortProduct.Fused.fields_eq,
      ShortProduct.Sparse.fields_eq,ShortProduct.Target.fields_eq,ShortProduct.fields_eq,Limb.prices_eq,Rapid.repair_eq]

variable (s : ℕ) (G : Batch.Engine) (B : Series.Block)

def recover (ps : List Test) :=
  let D := FixedAngle.board (Lattice.design s)
  let I := Branch.input G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (mend D M q I c fuel J)

theorem recover_eq (ps : List Test) :
    recover q c fuel s G B ps = Fast.recover q c fuel s G B ps := by
  simp only [recover,Fast.recover,Branch.input_eq,FixedAngle.board_eq,Layout.board_eq,mend_eq]

theorem recover_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : recover q c fuel s G B ps = true) : ForTilts s 0 q c false G B ts := by
  rw [recover_eq] at h
  exact Fast.recover_ok _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PriceRows.Strips
