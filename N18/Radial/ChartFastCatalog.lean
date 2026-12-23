import N18.Radial.ChartFastCompileProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


open N18.Interpolation.LabelLaw.Ball
open Fixed.Series (steps guardBits)
open Box.Poly (diff)

def makeTree (p : Power.P) :=
  (Raw.build steps ((Fixed.Series.encode guardBits p).map Raw.encode)).2

theorem makeTree_ok (p : Power.P) : makeTree p = encodeTree (Fixed.Series.make steps p) := by
  rw [makeTree,Raw.build_eq]
  rfl

def makeTable (p : Power.P) : Table :=
  let t := makeTree p
  let q := Fixed.Series.reverse false p
  if q = p then ⟨t,t,false⟩
  else if q = Power.scale (-1) p then ⟨t,t,true⟩
  else ⟨t,makeTree q,false⟩

theorem makeTable_ok (p : Power.P) : makeTable p = encodeTable (Fixed.Series.fromPower p) := by
  simp only [makeTable,makeTree_ok,Fixed.Series.fromPower,Fixed.Series.Table.build]
  split_ifs <;> rfl

def combine (p q : Power.P) : Duo := ⟨makeTable p,makeTable q⟩
def difference (d : ℚ) (p q : Power.P) :=
  makeTable (Power.scale d⁻¹ (Power.sub q p))

def makeLibrary (d : ℚ) (p q : Power.P) : Library :=
  ⟨combine p q,combine (diff p) (diff q),combine (diff (diff p)) (diff (diff q)),
    difference d p q,difference d (diff p) (diff q)⟩

theorem makeLibrary_ok (d : ℚ) (p q : Power.P) :
    makeLibrary d p q = encodeLibrary (Fixed.Series.library d p q) := by
  simp only [makeLibrary,combine,difference,makeTable_ok]
  rfl

def librarySet (d : ℚ) (p q : Box.Three) : Triple Library :=
  ⟨makeLibrary d p.base q.base,makeLibrary d p.lat q.lat,makeLibrary d p.axis q.axis⟩

theorem librarySet_ok (d : ℚ) (p q : Box.Three) :
    librarySet d p q = encodeTriple (Fixed.Series.Triple.catalog d p q) := by
  simp only [librarySet,makeLibrary_ok]
  rfl

end N18.Radial.Fast
