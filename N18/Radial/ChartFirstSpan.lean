import N18.Radial.ChartFirstIssue

namespace N18.Radial.Fast.Refine


structure Ridge where
  z : Word
  l : Word

structure Spacing where
  dy : Word
  cols : Int
  ends : Two Ridge

namespace Spacing

def widen (d : Word) := Word.pack 0 (d.prod d).half.half.half.b

def middle (d : Word) (a b : Ridge) : Ridge :=
  let e := widen d
  ⟨(a.z.add b.z).half.add e,(a.l.add b.l).half.add e⟩

def branch (W : Spacing) (along s : Bool) : Spacing :=
  if along then
    let m := middle W.dy W.ends.f W.ends.t
    let u := save2 fun b => if b = s then W.ends.get b else m
    ⟨W.dy.half,W.cols,u⟩
  else ⟨W.dy,W.cols*2,W.ends⟩

def sixth (x : Word) : Word := Word.pack (x.a/6) (up x.b 6)

def side (W : Spacing) (s : Bool) : Word :=
  let p := W.ends.get s
  let a := (W.dy.prod p.l).half
  let b := sixth ((p.z.prod W.dy).prod W.dy)
  if s then a.add b else a.sub b

def weight (W : Spacing) (s : Bool) :=
  max 1 (up ((W.side s).b*65536) (2*W.cols))

end Spacing

end N18.Radial.Fast.Refine
