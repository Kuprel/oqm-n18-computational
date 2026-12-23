import N18.Radial.ChartFirstRapid
import N18.Radial.ChartFirstFusedFieldProof
import N18.Radial.ChartFirstMotionGroup
import N18.Radial.ChartFastRepair

namespace N18.Radial.Fast.PriceRows.Rapid

open N18.Interpolation.LabelLaw.Ball.Chart

variable {r : Fin 13 → ℕ} {k n : ℕ} (D : Board r k) (X : Field r k) (M : Market) (q : ℕ)

theorem invoice_eq (P : Sheet (n+1)) :
    invoice D X (Word.encode (Pay.ratio 0)) P = Fast.total D X P P 0 false := by
  rw [invoice,Direct.lower_eq,PackedCost.lower_eq]
  exact Limb.lower_eq _ _ _ rfl

theorem repair_eq (m : ℕ) (P : Sheet (n+1)) :
    repair D X M q (Word.encode (Pay.ratio 0)) m P = Fast.repair D X M q m P := by
  induction m generalizing P with
  | zero =>
    simp only [repair,Fast.repair,payLower,invoice_eq,Tiers.actual_eq]
  | succ m ih =>
    simp only [repair,Fast.repair,invoice_eq,Tiers.actual_eq,ih,bump,raised]

variable (I : Input) (s l c : ℕ) (top : Bool)

def check (J : Edges.Store) (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let H := ShortProduct.Fused.fields D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) top J
    if top then settle D H M q (Word.encode (Pay.ratio T.gamma)) T.prior (Pay.fits s l T.gamma)
    else repair D H M q (Word.encode (Pay.ratio 0)) 0 T.prior

theorem check_eq (J : Edges.Store) :
    check D M q I s l c top J = Motion.check D I M s l q c top J := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [check,Motion.check,ShortProduct.Fused.fields_eq,settle,repair,invoice]

variable (G : Batch.Engine) (B : Series.Block)

def group (s l q c : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block) (ps : List Test) :=
  let D := Layout.board (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (check D M q I s l c top J)

theorem group_eq (ps : List Test) :
    group s l q c top G B ps = edgeGroup s l q c top G B ps := by
  rw [← Motion.group_eq]
  simp only [group,check_eq,Motion.group]

theorem group_ok (s l q c : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block)
    (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : group s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  simp only [group,check_eq] at h
  exact Motion.group_ok _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PriceRows.Rapid
