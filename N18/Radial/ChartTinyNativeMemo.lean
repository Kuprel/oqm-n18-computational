import N18.Radial.ChartTinyNativeGrid

namespace N18.Radial.TinyNative

/-- Cache the complete rate table as vectors, preventing an arity
optimization from rebuilding a row inside the expensive comparison. -/
structure Index (α : Type) where
  pos : Vector (Vector α 3) 22
  neg : Vector (Vector α 3) 22

@[noinline] def tabulate {α : Type} (f : Axis → α) : Index α :=
  let side (s : Bool) := Vector.ofFn fun i : Key => Vector.ofFn fun j : Fin 3 => f (i,s,j)
  ⟨side true,side false⟩

def Index.get {α : Type} (z : Index α) (i : Axis) :=
  ((if i.2.1 then z.pos else z.neg).get i.1).get i.2.2

@[noinline] def pack (ps : List Patch) : Vector (Vector Coeff 22) 22 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (Coeff.lookup i j ps).plus (Coeff.lookup j i ps)

@[noinline] def matrixCache (ps : List Patch) : Index (Index Rat) :=
  let a := pack ps
  tabulate fun i => tabulate fun j => ((a.get i.1).get j.1).apply i.2 j.2

def Index.read (z : Index (Index Rat)) (i j : Axis) : Rat :=
  (z.get i).get j

def run (D : Key → Node) (zs : List Band) (P : Book) (step : Rat)
    (ps : List Entry) (t p : Vec) (n : Nat) :=
  let d := stash D
  let m := matrixCache (ps.map (Entry.patch d.val))
  complete d.val zs && test (stash t).val m.read n (stash p).val
    (zs.map fun z => z.create d.val step P)

end N18.Radial.TinyNative
