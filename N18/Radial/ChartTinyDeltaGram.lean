import N18.Radial.ChartTinyDeltaSplit

namespace N18.Radial.TinyNative.Delta

namespace Rank

/-- Rows of an integer Gram certificate. -/
abbrev IntRows := Array (Array Int)

def levelOf (i : Axis) := i.1.val * 3 + i.2.2.val

def denomination : Int := 1000000000000000000000000

def raw (x : Array Int) (k : Nat) := x[k]?.getD 0

def dot (x y : Array Int) (ks : List Nat) :=
  (ks.map (fun k => raw x k * raw y k)).sum

def coordinates := List.range 66

def basis (X : IntRows) (i : Axis) := X[levelOf i]?.getD #[]

def product (X : IntRows) (i j : Axis) : Rat :=
  dot (basis X i) (basis X j) coordinates / (denomination * denomination : Rat)

def target (U : Cells) (D u : Values) (i j : Axis) :=
  (if i.1 = j.1 ∧ i.2.2 = j.2.2 then entry D i / 2 else 0) +
    entry u i * entry u j - U i j

def accepts (U : Cells) (D u : Values) (X : IntRows) :=
  every (fun i => decide (0 < entry D i ∧ 0 ≤ entry u i) &&
    every fun j => decide (product X i j ≤ target U D u i j))

end Rank

end N18.Radial.TinyNative.Delta
