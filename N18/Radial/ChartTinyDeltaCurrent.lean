import N18.Radial.ChartTinyDeltaBreeze

namespace N18.Radial.TinyNative.Delta


namespace Current
open Quick N18.Radial.TinyNative.Delta.Directed

def axes :=
  (List.finRange 22).flatMap fun i =>
    [true,false].flatMap fun b => (List.finRange 3).map fun j => (i,b,j)

def numbers (U : Cells) (ps : List Vane.Pane) :=
  (axes.flatMap fun i => axes.map (U i)) ++
  ps.flatMap fun P => P.e.caps.map Prod.snd ++ (List.finRange 3).map P.e.mass.get

def common (qs : List Rat) := qs.foldl (fun u v => Nat.lcm u v.den) 1

def put (d : Nat) (t : Rat) : Int := t.num * (d / t.den : Nat)

def unit (d : Nat) : Int := 2 * (d:Int) * radix

def finalUnit (d : Nat) : Int := unit d * d * d

structure Slice where
  y : Fast.Word
  caps : List (Key × Int)
  mass : Row Int

def slice (d : Nat) (P : Vane.Pane) : Slice :=
  ⟨P.y,P.e.caps.map (fun q => (q.1,put d q.2)),Vector.ofFn fun j => put d (P.e.mass.get j)⟩

abbrev Grid := Index (Index Int)

@[noinline] def grid (d : Nat) (U : Cells) : Grid :=
  tabulate fun i => tabulate fun j => put d (U i j)

def roof (y : Fast.Word) (a b : Int) :=
  let x := if a ≤ b then min y.a y.b else max y.a y.b
  (a+b)*radix + x*(a-b)

def bound (d : Nat) (xs : List (Int × Int)) :=
  let a := xs.foldl (fun x y => min x y.2) (100 * unit d)
  let b := xs.foldl (fun x y => max x y.2) 0
  min (b*d) (a*d+(xs.map fun z => z.1*(z.2-a)).sum)

def level (d : Nat) (m : Index Int) (P : Slice) (j : Fin 3) :=
  bound d (P.caps.map fun u =>
    (u.2,roof P.y (m.get (u.1,true,j)) (m.get (u.1,false,j))))

def fee (d : Nat) (m : Index Int) (P : Slice) (j : Fin 3) :=
  2 * max 0 (level d m P j) * P.mass.get j

def part (d : Nat) (m : Index Int) (P : Slice) :=
  ((List.finRange 3).map (fee d m P)).sum

def quote (d : Nat) (m : Index Int) (ps : List Slice) :=
  (((ps.map (part d m)).sum:Int):Rat) / (finalUnit d : Rat)

def choose (d : Nat) (M : Grid) (v : Values) (ps : List Slice) (b : Bool) : Values :=
  create fun i => if 1 ≤ i.1.val ∧ i.1.val ≤ 4 then
    quote d (M.get (i.1,b,i.2.2)) ps else entry v i

@[noinline] def prepare (U : Cells) (v : Values) (ps : List Vane.Pane) : Pair :=
  let d := common (numbers U ps)
  let M := grid d U
  let xs := ps.map (slice d)
  ⟨choose d M v xs true,choose d M v xs false⟩

@[noinline] def prepay (x : Wind) (ts : List Parcel) :=
  let d := x.desk
  let u := Quick.Fees.chargeFor { d with kernel := x.full } ts
  let ps := Vane.panels d.nodes d.frame ts
  prepare x.raw u ps

def check (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let p := (prepay x ts).active (contract d.kernel a)
  let bs := Breeze.stock d p ts
  Cap.allowed d.nodes x.full && d.allowed && every (fun i => decide (0 ≤ entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Midpoint.Fast.valid d.kernel d.t a
      ((Quick.Incremental.retainedClips d j bs).map Quick.Clip.decode) n z b ss

end Current
end N18.Radial.TinyNative.Delta
