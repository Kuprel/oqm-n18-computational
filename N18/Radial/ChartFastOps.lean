import N18.Radial.ChartFastBase

namespace N18.Radial.Fast


namespace Word

def unit : Int := 2199023255552

def zero : Word := ⟨0,0,none⟩
def one : Word := ⟨2199023255552,2199023255552,none⟩

@[inline] def isZero (x : Word) : Bool := x.raw.isNone && x.lo == 0 && x.hi == 0

def prod (x y : Word) := if x.isZero || y.isZero then zero else x.mul y

@[inline] def a (x : Word) := x.read.lo
@[inline] def b (x : Word) := x.read.hi

def sub (x y : Word) := x.add y.opp

def hull (x y : Word) : Word :=
  if x.raw.isNone && y.raw.isNone then ⟨min x.lo y.lo,max x.hi y.hi,none⟩
  else pack (min x.a y.a) (max x.b y.b)

def intersect (x y : Word) : Word :=
  if x.raw.isNone && y.raw.isNone then ⟨max x.lo y.lo,min x.hi y.hi,none⟩
  else pack (max x.a y.a) (min x.b y.b)

def clamp (x : Word) := x.intersect ⟨0,2199023255552,none⟩
def scale (n : Int) (x : Word) :=
  pack (min (n*x.a) (n*x.b)) (max (n*x.a) (n*x.b))

def two (x : Word) : Word :=
  if x.usable then ⟨min (x.lo+x.lo) (x.hi+x.hi),max (x.lo+x.lo) (x.hi+x.hi),none⟩
  else scale 2 x

def half (x : Word) := pack (x.a/2) (-((-x.b)/2))
def point (n : Int) := pack n n
def sym (x : Word) := pack (-x.b) x.b
def closer (x y : Word) := x.intersect y.sym
def near (x r : Word) := (x.add r.sym).intersect one.sym
def flip (s : Bool) (x : Word) := if s then x else x.opp

def positive (x : Word) :=
  pack ((unit*unit)/x.b) (-((-(unit*unit))/(max 1 x.a)))

def root (a : Int) : Int := Nat.sqrt (a*unit).toNat
def sqrt0 (x : Word) := pack (root (max 0 x.a)) (root x.b + 1)
def normal (x : Word) := (one.sub (x.prod x)).sqrt0.clamp

def spans (x : Word) : Bool :=
  if x.raw.isNone then x.lo ≤ 0 && 2199023255552 ≤ x.hi
  else x.a ≤ 0 && unit ≤ x.b

def goesLeft (x : Word) : Bool :=
  if x.raw.isNone then decide (x.hi ≤ 2199023255552) else decide (x.b ≤ unit)

def goesRight (x : Word) : Bool :=
  if x.raw.isNone then decide (2199023255552 ≤ x.lo) else decide (unit ≤ x.a)

end Word
end N18.Radial.Fast
