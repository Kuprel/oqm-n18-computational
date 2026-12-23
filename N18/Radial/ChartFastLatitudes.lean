import N18.Radial.ChartFastString

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


open Fixed (Interval)
open Fixed.Circle (level sc subdivide)


structure EndsAt where
  i : Fin 22
  j : Fin 22
  x : Interval
  d : Interval

def knot (v : Cache 22 Interval) (i : Fin 13) (g : Pair) : EndsAt :=
  let x := Lattice.startId g.1 g.2 i
  let y := Lattice.nextId g.1 g.2 i
  let h := v.get x
  ⟨x,y,h,(v.get y).sub h⟩

def stripAt (w : Four EndsAt) (D X : Interval) (g : Pair) : Strip :=
  let b := at4 w g
  let a := ((X.sub b.x).divide b.d).clamp
  let e := ((((X.rise D).mul D).mul D).divide b.d).quo 8
  ⟨b.i,b.j,Fixed.unit - a.a,a.b + e.b,
    Word.encode (if g = (true,true) then Fixed.nominal X else Interval.block 0)⟩

def heightFactor (z l d : Interval) (n j : ℕ) :=
  let c := (d.mul l).quo 2
  let e := ((z.mul d).mul d).quo 6
  (if 0 < j then c.add e else Interval.block 0).add
    (if j < n then c.sub e else Interval.block 0)

variable (L : Lattice.Layout)

def latitudes :=
  let V := cache level
  cache fun i : Fin 13 =>
    let w := save4 (knot V i)
    let n := L.rows i
    let a := Lattice.tick i.val
    let b := Lattice.tick (i.val+1)
    let d := L.vertical i
    fun j : ℕ =>
      let v := sc (subdivide a b n j)
      Latitude.mk (Word.encode v.1) (Word.encode v.2) (heightFactor v.1 v.2 d n j).b
        (save4 (stripAt w d v.1))

theorem latitudes_ok (i : Fin 13) (j : Fin (numRows L i)) :
    (latitudes L).get i j.val = latitude L i j := by
  simp only [latitudes,latitude,cache_ok]
  refine congrArg (fun f => Latitude.mk _ _ _ (save4 f)) ?_
  funext g
  simp only [stripAt,save4_ok,knot,cache_ok]
  rfl

def fresh (L : Lattice.Layout) :=
  let v := latitudes L
  prepare (r:=numRows L) guide (fun i j => v.get i j.val) (direction L)

theorem fresh_ok : fresh L = board L := by
  rw [fresh,board]
  have h : (fun i (j : Fin (numRows L i)) => (latitudes L).get i j.val) = latitude L := by
    funext i j
    exact latitudes_ok _ _ _
  rw [h]

end N18.Radial.Fast
