import N18.Radial.ChartMidTrace

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Limb

variable {n : Nat}

@[inline] def sum (f : Fin n → Int64) :=
  Fin.foldl n (fun a i => plus a (f i)) 0

@[inline] def mean (w : Cache n Int64) (f : Fin n → Bool → Int64) :=
  sum fun i => times (w.get i) (plus (f i true) (f i false))

structure Point where
  cos : Int64
  coords : Cache 9 Int64

def shrink (p : Packed) : Point :=
  ⟨ofInt p.1,cache (fun i => ofInt (p.2.get i))⟩

def shrinkGrid (p : Grid n Packed) : Grid n Point :=
  grid fun i s j t => shrink (cell p i s j t)

@[inline] def integrand (z : Point) (i j : Fin 9) :=
  times (times (z.coords.get i) (z.coords.get j)) z.cos

def average (w : Cache n Int64) (m : Grid n Point) (i j : Fin 9) :=
  mean w (fun u s => mean w (fun v t => integrand (cell m u s v t) i j))

def shrinkWeights (w : Cache n Int) := cache (fun i => ofInt (w.get i))

def matrix (w : Cache n Int) (p : Grid n Packed) : Matrix9 :=
  let a := shrinkWeights w
  let m := shrinkGrid p
  let lower : Matrix9 := cache fun i => cache fun j =>
    if j.val ≤ i.val then
      resolve (average a m i j) (fun _ =>
        doubleMean w.get (fun k s l b => gramEntry (cell p k s l b) i j))
    else 0
  cache fun i => cache fun j =>
    if j.val ≤ i.val then get9 lower i j else get9 lower j i

def tables (a b : Prepared) (x y : Knots n Circle)
    (w : Cache n Int) (roles : Four Role) : Four Matrix9 :=
  let g := sampleGrid a b x y
  save4 (fun p => matrix w ((at4 roles p).pack g))

end Limb

end N18.Radial.MidCalc
