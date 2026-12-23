import N18.Radial.ChartFirstBranchProof

namespace N18.Radial.Fast.Branch

open N18.Interpolation.LabelLaw.Ball.Chart
open N18.Interpolation.LabelLaw.Ball
open Fixed.Series (steps guardBits)
open Box.Poly (diff)

def tree (p : Power.P) :=
  (build steps ((Fixed.Series.encode guardBits p).map Raw.encode)).2

theorem tree_eq (p : Power.P) : tree p = makeTree p := by rw [tree,build_eq,makeTree]

def table (p : Power.P) : Table :=
  let t := tree p
  let q := Fixed.Series.reverse false p
  if q = p then ⟨t,t,false⟩
  else if q = Power.scale (-1) p then ⟨t,t,true⟩
  else ⟨t,tree q,false⟩

theorem table_eq (p : Power.P) : table p = makeTable p := by
  simp only [table,tree_eq,makeTable]

def pair (p q : Power.P) : Duo := ⟨table p,table q⟩
def gap (d : ℚ) (p q : Power.P) := table (Power.scale d⁻¹ (Power.sub q p))

def library (d : ℚ) (p q : Power.P) : Library :=
  ⟨pair p q,pair (diff p) (diff q),pair (diff (diff p)) (diff (diff q)),
    gap d p q,gap d (diff p) (diff q)⟩

theorem library_eq (d : ℚ) (p q : Power.P) : library d p q = makeLibrary d p q := by
  simp only [library,pair,gap,table_eq,makeLibrary,combine,difference]

def catalog (d : ℚ) (p q : Box.Three) : Triple Library :=
  ⟨library d p.base q.base,library d p.lat q.lat,library d p.axis q.axis⟩

theorem catalog_eq (d : ℚ) (p q : Box.Three) :
    catalog d p q = librarySet d p q := by
  simp only [catalog,library_eq,librarySet]

variable (G : Batch.Engine) (B : Series.Block)

def sweeps :=
  let p := if B.polar then Records.polar else Records.low
  let v := save2 fun s => catalog G.d (Box.Three.ofData p s) (Box.Three.ofData G.q s)
  let h := save4 Balance.floorWord
  let D := Fixed.Series.coefficient G.d⁻¹
  let V := cache Fixed.Circle.level
  cache fun i : Fin 13 =>
    Sweep.mk (Word.encode D) v.get
      (at4 (save4 fun g => encodeRates (atRates V Bank.baseWords G.E D g i))) (at4 h)

theorem sweeps_eq : sweeps G B = quick G B := by
  simp only [sweeps,catalog_eq,quick,families]

def input (s : ℕ) :=
  let S := Fixed.Series.stride B
  let L := Lattice.design s
  Input.mk (sweeps G B) (cache (fun i => encodeSizes (S.sizes L i)))

theorem input_eq (s : ℕ) : input G B s = fixedInput G B s := by
  rw [input,sweeps_eq,fixedInput]

end N18.Radial.Fast.Branch
