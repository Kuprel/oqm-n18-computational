import N18.Radial.ChartLatitudeMeridianCompact
import N18.Radial.ChartLatitudeMeridianWind

namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Packing.Wire

/-- Read unsigned base-32 integers. The high bit indicates another digit.
All decoded data are proposals and are checked again by the proof checker. -/
def digit (s : ℕ × List ℕ) (c : Char) : ℕ × List ℕ :=
  let v := c.toNat
  let d := if v < 92 then v - 62 else v - 63
  let n := s.1*32 + d%32
  if d < 32 then (0,n::s.2) else (n,s.2)

def values (s : String) : List ℕ :=
  (s.toList.foldl digit (0,[])).2.reverse

def diff (n : ℕ) : ℤ :=
  if n%2 = 0 then ((n/2:ℕ):ℤ) else -((n/2:ℕ):ℤ)-1

structure Memory where
  last : List ℤ
  change : List ℤ
  entries : List LanternPack.Stamp
  groups : List SignedPack.Section

def wide (width : ℕ) (vs : List ℤ) : ℕ :=
  let base := 2^width
  vs.foldr (fun v q => q * base + v.toNat) 0

def next (h : ℕ) (m : Memory) (s : String) : Memory :=
  let ns := values s
  let change := List.zipWith (· + ·) m.change (ns.tail.map diff)
  let last := List.zipWith (· + ·) m.last change
  let stamp : LanternPack.Stamp :=
    ⟨ns.headD 0,wide 16 (last.take h),wide 40 (last.drop h) * 2^240⟩
  ⟨last,change,stamp :: m.entries,m.groups⟩

def group (h : ℕ) (m : Memory) (s : String) : Memory :=
  let v := (s.splitOn ";").foldl (next h) m
  let stop := (v.entries.headD ⟨0,0,0⟩).stop
  ⟨v.last,v.change,[],⟨stop,v.entries.reverse⟩ :: v.groups⟩

def stages (h : ℕ) (s : String) : List SignedPack.Section :=
  let z : List ℤ := List.replicate (h+48) 0
  ((s.splitOn "!").foldl (group h) ⟨z,z,[],[]⟩).groups.reverse

def leaf (s : String) : List LanternPack.Stamp :=
  ((stages 4 s).headD ⟨0,[]⟩).ts

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Packing.Wire
