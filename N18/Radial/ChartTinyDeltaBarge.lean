import N18.Radial.ChartTinyDeltaMoor
import N18.Radial.ChartTinyDeltaGust
import N18.Radial.ChartFirstInlandPunt

namespace N18.Radial.TinyNative.Delta.Barge

open N18.Radial.Fast N18.Radial.Fast.ShortProduct Quick

def nums (r : Factor) (q : Rat) (a : Arc) (k e : Word) : Row Rat :=
  let v := Punt.value (Mast.top Shade.flat a k e 0)
  let y := if r.use then q/2 * Punt.value (Mast.top (Glint.shift r q) a k e 2)
    else Punt.value (Mast.top r a k e 1)
  ⟨#[min (Punt.value (Mast.top r a k e 0)) v,min y v,min (Punt.value (Mast.top r a k e 2)) v],rfl⟩

def sheet (F : @& Punt.Family) (g : Base) (b : BandData) (l u : Rat) (P : Position) :=
  let caps := Punt.sample (Punt.line F b.k.straight b.b) P.z.a P.z.b
  let d := Word.one.subB (Bolt.mul P.z P.z)
  let v := Punt.angle P d
  let w : Weights := ⟨Punt.value v.a,Punt.value v.b⟩
  let h := Bolt.mul (Word.one.subB (Bolt.mul P.f P.f)) d.positive
  let r : Factor := ⟨decide (0 < d.a),max 0 h.a,max 0 h.b⟩
  let m := nums r (Glint.tune w) b.a g.ik (encode (u-l))
  Vane.Pane.mk ⟨caps,w,m⟩ (Vane.longitude P)

def loss (F : @& Punt.Family) (g : Base) (q : Rat) (t : Sky.Tile) :=
  if t.y.l < t.f then
    let b := t.y.b
    let v := Strata.prepare g b t.y.l (q*t.f)
    let P := Strata.position g v b.a.lon
    [sheet F g b t.y.l t.f P]
  else []

@[noinline] def prepay (D : Key → Node) (U : TinyNative.Cells) (g : Base) (ts : List Sky.Tile) :=
  let F := Punt.family (Outline.family D)
  Moor.prepare U (ts.flatMap (loss F g (Fjord.stretch g)))

end N18.Radial.TinyNative.Delta.Barge
