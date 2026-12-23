import N18.Radial.ChartLatitudeFluxCredit
import N18.Radial.ChartMidMeridianTable

namespace N18.Radial.TinyNative.Delta.Shifted.Express
open Quick N18.Radial.Fast

def piece (P : Vane.Pane) (u : Row Rat) (q : Rat)
    (v : Meter.Grid) (k : Key × Rat) : Meter.Grid :=
  let x := Envelope.height P.e.caps k.1
  let ys := fun b =>
    let a := x * Shifted.side P.y b
    Vector.ofFn fun j : Fin 3 => max 0 (Meridian.Table.ceilTriple a (u.get j) q)
  ⟨pay v.pos (ys true) (k.1,1),pay v.neg (ys false) (k.1,1)⟩

def charge (v : Meter.Grid) (P : Vane.Pane) (q : Rat) : Meter.Grid :=
  P.e.caps.foldl (piece P (Vector.ofFn (shape P.e.weights)) q) v

def panel (hs : List Outline.Hat) (p : Position) : Vane.Pane :=
  ⟨⟨Outline.sample hs (rat p.z.a) (rat p.z.b),p.weights,Vector.replicate 3 0⟩,
    Vane.longitude p⟩

def origin (s : Stream.Slice) (z : Stream.Face) : Word :=
  ((encode z.k.root).add ((Cap.envelope 0 (2*s.δ)).flip z.pos)).clamp.clamp

@[noinline] def add (s : Stream.Slice) (z : Stream.Face) (hs : List Outline.Hat)
    (r w y b : Word) (d : Rat) (v : Meter.Grid) (a : Arc) : Meter.Grid :=
  let t := w.prod a.lon
  let f := y.add (s.w.prod t)
  if (f.flip z.j).b < 0 then v else
  let m := s.δ + max 0 (rat (t.flip (!z.pos)).b)
  if m = 0 then v else
  let x := Word.one.prod (b.sub (s.h.prod t))
  let E := Word.one.flip z.j
  let p : Position := ⟨r,(E.prod f).clamp,E,x,t,f⟩
  charge v (panel hs p) (m/d)

@[noinline] def face (F : Outline.Family) (s : Stream.Slice) (ts : List Arc)
    (v : Meter.Grid) (z : Stream.Face) :=
  if z.k.root = 0 ∧ z.pos = false then v else
  let r := origin s z
  let hs := Outline.line F z.k.straight z.g
  ts.foldl (add s z hs r r.normal (s.h.prod r) (s.w.prod r) (2^s.n)) v

@[noinline] def compute (D : Key → Node) (s : Stream.Slice) :=
  Stream.faces.foldl (face (Outline.family D) s (arcRow s.n)) (Index.mk empty empty)

end N18.Radial.TinyNative.Delta.Shifted.Express
