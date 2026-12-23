import N18.Radial.ChartMidJetScalar

namespace N18.Radial.Fast.ShortProduct.Blend

@[inline] def lo (x y : Word) := Lanes.minimum x.lo x.hi y.lo y.hi
@[inline] def hi (x y : Word) := -Lanes.minimum (-x.hi) (-x.lo) y.lo y.hi

@[inline] def narrow (l : Lookup) (x y : Word) :=
  Bolt.nearby x && Bolt.nearby y && Bolt.nearby l.left.p && Bolt.nearby l.left.q &&
    Bolt.nearby l.right.p && Bolt.nearby l.right.q

@[inline] def below (v : Ends) (x y : Word) := lo v.p x + lo v.q y
@[inline] def above (v : Ends) (x y : Word) := hi v.p x + hi v.q y

/-- The two affine endpoints share their input bounds. Emit only the hull. -/
def blend (l : @& Lookup) (x y : @& Word) :=
  if narrow l x y then
    ⟨min (below l.left x y) (below l.right x y),
      max (above l.left x y) (above l.right x y),none⟩
  else (Fused.interpolate l.left x y).hull (Fused.interpolate l.right x y)

def pair (v : Duo) (l : Lookup) :=
  blend l (Fused.query v.base l.route) (Fused.query v.dest l.route)

def value (t : Triple Library) (l : Lookup) (z u : Word) :=
  Fused.acc (Fused.acc (pair t.base.val l) z (pair t.lat.val l)) u (pair t.axis.val l)

def measure (v : Duo) (l : Lookup) (a b : Edges.PairIndex) (q : Edges.Request) :=
  let x := Edges.fetch v.base a q
  let y := Edges.fetch v.dest b q
  Values.mk (blend l x y) y

def read (t : Library) (s : Edges.Shelf) (l : Lookup) (q : Edges.Request) :=
  let u := measure t.val l s.v₀ s.v₁ q
  let v := measure t.dx l s.x₀ s.x₁ q
  let z := measure t.dxx l s.xx₀ s.xx₁ q
  let c := Fused.acc (Edges.fetch t.dc s.c q) l.w u.dest
  let cx := Fused.acc (Edges.fetch t.dcx s.cx q) l.w v.dest
  Partials.mk u.mix v.mix z.mix c cx u.dest v.dest

def sample (t : Triple Library) (s : Triple Edges.Shelf) (l : Lookup) (q : Edges.Request) :=
  Triple.mk (read t.base s.base l q) (read t.lat s.lat l q) (read t.axis s.axis l q)

end N18.Radial.Fast.ShortProduct.Blend
