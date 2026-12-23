import N18.Radial.ChartMidScatter

namespace N18.Radial.MidCalc
open N18.Radial.Fast


open N18.Interpolation.Shells.Moment

namespace Aggregate

variable {n m k : Nat}

def firstRow {α : Type} (x : α) (f : Fin n → α) (i : Fin (n+1)) :=
  if h : i.val = 0 then x else f ⟨i.val-1,by have := i.isLt; omega⟩

def zden : Int := 6000
def qden : Int := 36195

def together (A : Pair → Ledger n) :=
  ((A (true,true)).add (A (false,true))).add ((A (true,false)).add (A (false,false)))

def orient (dual : Bool) (z : Fin n → Int) (A : Ledger (n+1)) : Ledger (n+1) :=
  ⟨Mat.save (fun i j => A.K i j*zden),
    cache fun i =>
      if dual then firstRow 0 z i * Ledger.den - A.vec.get i*zden else A.vec.get i*zden,
    (if dual then A.base+Ledger.den else A.base)*zden⟩

def prepend (dual : Bool) (B : Block n (k+1)) : Block (n+1) (k+1) :=
  firstRow (fun j => if j=0 then (if dual then priceUnit else -priceUnit) else 0) B

def move (a : Int) (U : Block n k) (D : Block n m) (Y : Block m (k+1)) : Mat n (k+1) :=
  Mat.save fun i j =>
    firstRow 0 (fun h => a*U i h) j + sumI fun h => D i h * Y h j

def normDen := zden*Ledger.outerDen
def squareDen := normDen/(2*priceUnit^2)
def shiftDen := normDen/priceUnit^3

def fee (Y : Block m (k+1)) (X : Block n (k+1)) (b : Fin n → Int) (i j : Fin (k+1)) :=
  (sumI fun h => Y h i*Y h j)*squareDen -
    if i = 0 then (sumI fun h => X h j*b h)*shiftDen else 0

def joined (Y : Block m (k+1)) (X : Block n (k+1)) (b : Fin n → Int)
    (A : Ledger (n+1)) (dual : Bool) (z : Fin n → Int)
    (B : Block n (k+1)) : Mat (k+1) (k+1) :=
  let P := Mat.project (orient dual z A) (prepend dual B)
  Mat.save fun i j => Mat.read P i j + fee Y X b i j

end Aggregate

end N18.Radial.MidCalc
