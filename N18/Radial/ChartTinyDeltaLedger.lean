import N18.Radial.ChartTinyDeltaFactor

namespace N18.Radial.TinyNative.Delta

namespace Rank

/-- The two integer coefficients of one Bernstein control. -/
structure Control where
  a : Int
  b : Int

def make (w d x y cost : Int) : Control :=
  ⟨w*scale*cost - d*x*y, (x+y)*scale⟩

def ledger (w t c : Int) : List Event → Int → Int → Int → Int → List Control
  | [],_,_,_,_ => []
  | e::es,p,d,m,b =>
    let h := d*(e.p-p)
    let k := m+h
    let f := b+(e.p+p)*h
    let x := max 0 (m-c)
    let y := max 0 (k-c)
    make w t x y (b+p*h) :: make w t y y f :: ledger w t c es e.p (d+e.d) k f

def bound (l h a b : Int) : Int :=
  if a < 0 then -1
  else if b ≤ 0 then 0
  else if 0 < l && 2*a ≤ b*l then charge (max 0 (b*l-a)) (scale^2*l^2)
  else if 0 < h && b*h ≤ 2*a then charge (max 0 (b*h-a)) (scale^2*h^2)
  else if 0 < a then charge (b^2) (4*a*scale^2)
  else -1

def maximum (l h v : Int) : List Control → Int → Int
  | [],r => r
  | g::gs,r =>
    let u := bound l h g.a (g.b*v)
    if 0 ≤ u then maximum l h v gs (max u r) else -1

structure Statement where
  valid : Bool
  controls : List Control

def record (w d c : Rat) (es : List Event) :=
  let y := Reserve.relief c
  let js := es.mergeSort fun a b => a.p ≤ b.p
  let a := (w*scale).floor
  let t := -(-d*scale).floor
  Statement.mk (decide (0 < Reserve.search y js 0 0 0 0 1))
    (ledger a t y js 0 0 0 0)

end Rank

end N18.Radial.TinyNative.Delta
