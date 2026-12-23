import N18.Radial.ChartFirstFixedRows

namespace N18.Radial.Fast.PriceRows.Pine

open Direct (roundedUp)

structure Entries where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def Entries.get (v : Entries) (i : Slot) : Int :=
  if i.1 then
    if i.2.val = 0 then v.a else if i.2.val = 1 then v.b else v.c
  else if i.2.val = 0 then v.d else if i.2.val = 1 then v.e else v.f

@[inline] def Entries.sum (v : @& Entries) :=
  (v.a+(v.b+v.c)) + (v.d+(v.e+v.f))

def plain (z : Int) (q : @& Six) :=
  let f := fun i => PackedCost.times z (from6 q i)
  Entries.mk (f (true,0)) (f (true,1)) (f (true,2))
    (f (false,0)) (f (false,1)) (f (false,2))

def scale (z : Int) (q : @& Six) (w : @& Block) :=
  if w.valid && PackedCost.fits z then
    let a := Limb.word z
    Entries.mk (roundedUp a w.a) (roundedUp a w.b) (roundedUp a w.c)
      (roundedUp a w.d) (roundedUp a w.e) (roundedUp a w.f)
  else plain z q

def sum (a b x y : Int) :=
  let t := PackedCost.merge (PackedCost.term a x) (PackedCost.term b y)
  if t.ok then PackedCost.finish t else up (a*x+b*y) Word.unit

def point (g : @& Guide) (z : @& Strip) (m : Int) (q : @& Six) (w : @& Block) :=
  let l := scale z.left q w
  let r := scale z.right q w
  let a := l.sum
  let b := r.sum
  let s := sum a b (g.price.get z.first) (g.price.get z.second)
  let t := sum a b (g.corner.get z.first) (g.corner.get z.second)
  let x := Weights.mk z.first z.second l.get r.get m z.nominal
  Site.mk x (PackedCost.times m (max 0 (s-z.nominal.a))) (PackedCost.times m t)

variable {r : Fin 13 → Nat} {c : Nat}

/-- Compute the bearing block once per column and the cell weight
once per row and column. All four sign choices use those values. -/
def slice (d : Guide) (z : Latitude) (y : Cache c Direction) (p : Cache c Block) : Slice c :=
  ⟨z.z,z.l,cache fun j =>
    let k := y.get j
    let m := max 1 (up (z.total*65536) k.divisor)
    let w := p.get j
    let f := fun (g : Strip) => point d g m k.az w
    ⟨⟨f z.group.t.t,f z.group.t.f⟩,⟨f z.group.f.t,f z.group.f.f⟩⟩⟩

def setup (d : Guide) (z : (i : Fin 13) → Fin (r i) → Latitude) (y : Fin c → Direction) : Board r c :=
  let a := cache y
  let p := cache fun j => row (from6 (a.get j).az)
  ⟨cache (fun k => (a.get k).y),keep fun i => cache fun j => slice d (z i j) a p⟩

end N18.Radial.Fast.PriceRows.Pine
