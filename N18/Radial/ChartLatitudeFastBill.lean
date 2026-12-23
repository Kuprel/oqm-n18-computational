import N18.Radial.ChartMidMeridianBrisk
import N18.Radial.ChartMidMeridianSounder

namespace N18.Radial.TinyNative.Delta.Meridian.FastBill
open Shifted

structure Box where
  lo : Rat
  hi : Rat
  small : Rat
  large : Rat

structure Row where
  right : Rat
  low : Array Nat
  high : Array Nat

def location (i : Axis) :=
  6 * i.1.val + (if i.2.1 then 0 else 3) + i.2.2.val

def lookup (a : Array Nat) (i : Axis) : Rat :=
  (a[location i]?.getD 0 : Nat) / (1000000000 : Rat)

def rate (s : Row) (b : Bool) (i : Axis) :=
  lookup (if b then s.high else s.low) i

structure Window where
  left : Rat
  right : Rat
  low : Rat
  high : Rat

structure Bounds where
  low : Rat
  high : Rat

def costs (z : Window) (b : Bool) (i : Axis) : Rat → List Row → Bounds
  | _, [] => ⟨2,-2⟩
  | l, s :: ss =>
    let r := s.right
    let m := (r-l)*rate s b i
    let u := costs z b i r ss
    let sa := if l ≤ z.left then min (-l*z.low) (m-r*z.low) else 2
    let sb := if z.right ≤ r then max (-l*z.high) (m-r*z.high) else -2
    ⟨min sa (m+u.low),max sb (m+u.high)⟩

def score (z : Window) (u : Rat) := z.low+z.high+(z.low-z.high)*u

def spread (P : Box) (z : Window) :=
  let x := P.hi*P.large
  max 0 (max (score z (P.lo*P.small)) (score z x) / (1-x^2))

def charge (P : Box) (z : Window) (p : Bounds) (t c : Rat) :=
  p.high - p.low + (z.high - z.low)*t +
    c*spread P z*(1+P.lo^2-2*P.lo*t)

def cap (P : Box) (z : Window) (p : Bounds) :=
  let m := fun t => max (charge P z p t P.small / P.small) (charge P z p t P.large / P.large)
  max (m P.lo) (m P.hi)

structure Memo where
  l : Rat
  d : Rat
  e : Rat
  sheet : List Row
  low : Row
  high : Row

def ask (P : Box) (a : Memo) (b : Bool) (i : Axis) :=
  let z := Window.mk a.d a.e (rate a.low b i) (rate a.high b i)
  cap P z (costs z b i a.l a.sheet)

def blendBill (a b r : Rat) := (1-r)*a + r*b

def total (P : Box) (a : Memo) (i : Axis) :=
  let f := blendBill (ask P a false i) (ask P a true i)
  max (f (P.small/(3/50))) (f (P.large/(3/50)))

@[noinline] def test (P : Box) (a : Memo) (w : Axis → Rat) :=
  Current.axes.all fun i =>
    decide (total P a i ≤ w i ∧ (9 ≤ i.1.val → w i = 0))

end N18.Radial.TinyNative.Delta.Meridian.FastBill
