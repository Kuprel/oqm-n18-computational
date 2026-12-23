import N18.Radial.ChartMidShortShelfProof
import N18.Radial.ChartMidMeterDueProof
import N18.Radial.ChartLatitudeRetailProof
import N18.Radial.ChartMidSprigCatalog
import N18.Radial.ChartMidPineProof
import N18.Radial.ChartMidJetJointProof

namespace N18.Radial.Fast.PriceRows.Stock
open N18.Interpolation.LabelLaw.Ball.Chart
open ShortProduct

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Fin 13 → ℕ} {k : ℕ}

def check (D : Board r k) (A : Clerk.Register r k) (M : Market) (q : ℕ) (I : Input)
    (s l c : ℕ) (J : Two Rack.Catalog) (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let H := ShortProduct.ShortShelf.fields D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) J
    Meter.settle A H M q (Word.encode (Pay.ratio T.gamma)) T.prior (Pay.fits s l T.gamma)

theorem check_eq (D : Board r k) (M : Market) (q : ℕ) (I : Input)
    (s l c : ℕ) (J : Edges.Store) (h : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source) :
    check D (Clerk.prepare D) M q I s l c (Rack.prepare (Couplet.prepare (Joint.load (I.sweeps.get 0).source J))) =
      Strips.check D M q I s l c true J := by
  funext p
  rcases p with ⟨t,_|T⟩
  · rfl
  · simp only [check,Meter.settle_eq,Strips.check,ShortProduct.ShortShelf.fields_correct,Joint.fields_eq _ _ _ _ _ h,if_true]

variable (s l q c : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block)

def input (G : Batch.Engine) (B : Series.Block) (s : ℕ) :=
  let S := Fixed.Series.stride B
  let L := Lattice.design s
  Input.mk (Sprig.sweeps G B) (cache (fun i => encodeSizes (S.sizes L i)))

def group (ps : List Test) :=
  if top then
    let D := Pine.board (Lattice.design s)
    let I := input G B s
    let M := formMarket (G.A c)
    let J := Edges.load (I.sweeps.get 0).source
    let K := Rack.prepare (Couplet.prepare (Joint.load (I.sweeps.get 0).source J))
    ps.all (check D (Clerk.prepare D) M q I s l c K)
  else FixedGrid.group s l q c false G B ps

theorem group_eq (ps : List Test) :
    group s l q c top G B ps = FixedGrid.group s l q c top G B ps := by
  cases top
  · rfl
  · have hi : input G B s = Branch.input G B s := by
      simp only [input,Branch.input,Sprig.sweeps_eq]
    have h (i : Fin 13) :
        ((Branch.input G B s).sweeps.get i).source = ((Branch.input G B s).sweeps.get 0).source := by
      simp only [Branch.input,Branch.sweeps,cache_ok]
    simp only [group,if_true,hi,Pine.board_eq,FixedGrid.group,check_eq _ _ _ _ _ _ _ _ h]

theorem group_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : group s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  rw [group_eq] at h
  exact FixedGrid.group_ok _ _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PriceRows.Stock
