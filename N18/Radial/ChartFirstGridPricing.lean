import N18.Radial.ChartFirstFixedRowsProof

namespace N18.Radial.Fast.PriceRows.FixedGrid

open N18.Interpolation.LabelLaw.Ball.Chart

variable (s l q c : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block)

def group (ps : List Test) :=
  let D := FixedRows.board (Lattice.design s)
  let I := Branch.input G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (Strips.check D M q I s l c top J)

theorem group_eq (ps : List Test) :
    group s l q c top G B ps = edgeGroup s l q c top G B ps := by
  rw [← Strips.group_eq]
  simp only [group,FixedRows.board_eq,Strips.group]

theorem group_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : group s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  simp only [group,FixedRows.board_eq] at h
  exact Strips.group_ok _ _ _ _ _ _ _ _ _ e h

def recover (q c fuel s : ℕ) (G : Batch.Engine) (B : Series.Block) (ps : List Test) :=
  let D := FixedRows.board (Lattice.design s)
  let I := Branch.input G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (Strips.mend D M q I c fuel J)

theorem recover_eq (fuel : ℕ) (ps : List Test) :
    recover q c fuel s G B ps = Fast.recover q c fuel s G B ps := by
  rw [← Strips.recover_eq]
  simp only [recover,FixedRows.board_eq,Strips.recover]

theorem recover_ok (q c fuel s : ℕ) (G : Batch.Engine) (B : Series.Block)
    (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : recover q c fuel s G B ps = true) : ForTilts s 0 q c false G B ts := by
  simp only [recover,FixedRows.board_eq] at h
  exact Strips.recover_ok _ _ _ _ _ _ _ _ e h

end N18.Radial.Fast.PriceRows.FixedGrid
