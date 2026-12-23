import N18.Majority.Levels
/-!
# Reading the finite witnesses

Seven ASCII characters encode one nonnegative integer. The supplied
weights and radii are candidates subject to geometric checks. The
height arrays are suggestions for the allocation, with no regularity
or monotonicity assumed.
-/
namespace N18.Majority.Packet

open Harmonic
open Harmonic.Packet (word)

def hatAt (b : ByteArray) (j : Nat) : Hat :=
  ⟨⟨word b j % 33,by omega⟩,word b (j+1),word b (j+2),word b (j+3)⟩

def northAt (b : ByteArray) (j : Nat) : North :=
  ⟨⟨3 * word b j,word b (j+1),word b (j+2)⟩,hatAt b (j+3)⟩

def tripleAt (b : ByteArray) (j : Nat) : Triple :=
  let x := word b j
  ⟨word b (j+6),x,⟨2*x,word b (j+1),word b (j+2)⟩,
    ⟨2*U+x,word b (j+3),word b (j+4)⟩,word b (j+5),
    hatAt b (j+7),hatAt b (j+11),hatAt b (j+15),hatAt b (j+19),hatAt b (j+23)⟩

def rays (b : ByteArray) (j n : Nat) : List Ray :=
  (List.range n).map fun i => ⟨word b (j+2*i),word b (j+2*i+1)⟩

def spec (src : String) : Spec :=
  let b := src.toUTF8
  let r := word b 2
  let s := word b 3
  let x := word b 4
  let y := word b 5
  let t := word b 6
  let l := 7 + 7*r
  let a := l + 27*s
  let f := a + 2*x
  let o := f + 2*y
  ⟨word b 0, word b 1,
    (List.range r).map (fun i => northAt b (7+7*i)),
    (List.range s).map (fun i => tripleAt b (l+27*i)), rays b a x, rays b f y,
    (List.range t).map fun i => ⟨word b (o+2*i),word b (o+2*i+1)⟩⟩

def model (b : ByteArray) : Model :=
  let width := word b 4
  let matrix := fun s : Bool => Vector.ofFn fun i : Pos => Vector.ofFn fun j : Pos =>
    if i.val < 13 && (if s then j.val < width else j.val < 13) then
      let a := 7 + 3*((13+width)*i.val + (if s then 13 else 0) + j.val)
      Profile.mk (word b a) (word b (a+1)) (word b (a+2))
    else ⟨0,0,0⟩
  let a := matrix false
  let z := matrix true
  ⟨word b 0,word b 1,word b 2,word b 3,word b 4,word b 5,word b 6,
    fun s i j => ((if s then z else a).get i).get j⟩

def vertex (src : String) : Vertex :=
  let b := src.toUTF8
  let a := 7+39*(13+word b 4)
  ⟨model b,fun z => ⟨word b (a+3*z.id),word b (a+3*z.id+1),word b (a+3*z.id+2)⟩⟩

def quoteAt (b : ByteArray) (k : Nat) : Quote :=
  let a := Vector.ofFn fun i : Pos =>
    let o := 39*k + i.val
    let term (j : Nat) := (word b (o+j):Int)-2*H
    if i.val < 13 then Coeff.mk (term 0) (term 13) (term 26) else ⟨0,0,0⟩
  a.get

def witness (fees b : ByteArray) (off k : Nat) : Witness :=
  let a := word b k
  let l := word b a % 129
  ⟨quoteAt fees (off+k),word b (a+1),word b (a+2),l,
    book (fun j i =>
      let v := (if i.2.1 then 13 else 0) + (if i.2.2 then 26 else 0)
      if i.1.val < 13 then word b (a+3+52*j.val+v+i.1.val) else 0)⟩

def checkRows (p : Vertex) (g : Spec) (fees src : String) (off len : Nat) : Bool :=
  let b := src.toUTF8
  let c := fees.toUTF8
  ((g.tilts.drop off).take len).zipIdx.all fun x =>
    accept p g x.1 (witness c b off x.2)

def details (p : Vertex) (g : Spec) (fees src : String) (off len : Nat) : List Verdict :=
  let b := src.toUTF8
  let c := fees.toUTF8
  ((g.tilts.drop off).take len).zipIdx.map fun x =>
    inspectRow p g x.1 (witness c b off x.2)

end N18.Majority.Packet
