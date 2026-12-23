import N18.Majority.Packets
import N18.Harmonic.Shield

/-!
# Integer checks for the northern price on each closed box

The four prices on an edge of the mesh have common coefficients in the
angular variable. Subdivide their two interpolation parameters on a
dyadic grid. Work with exact numerators throughout.
-/
namespace N18.Majority.Fence
open Harmonic Harmonic.Tiny Harmonic.Shield

def negative (p : Poly) (k : Int) (a : Shield.Lines) :=
  let v := if a.useHi then hits (a.t-a.c) a.hi else first
  let w := hits (a.top+a.c) a.lo
  (v.n == 0 || nonpositive (line p k (a.c+a.t) (-a.hi)) first v) &&
  ((v.n*w.d == w.n*v.d) || nonpositive (line p k (2*a.c) 0) v w) &&
  (w.n == w.d || nonpositive (line p k (a.c-a.top) a.lo) w last)

abbrev Seg := Fin 12
def index (j : Fin 13) : Pos := ⟨j.val,by omega⟩
def node (j : Fin 13) := knotN.get j * (U/1000)
def L (j : Seg) := node j.castSucc
def R (j : Seg) := node j.succ

def interpI (d n : Int) (a b : Coeff) : Coeff :=
  ⟨(d-n)*a.a+n*b.a,(d-n)*a.b+n*b.b,(d-n)*a.c+n*b.c⟩

def variableAt (j : Seg) (w : Quote) (z : Nat) :=
  interpI ((R j:Int)-L j) ((z:Int)-L j) (w (index j.castSucc)) (w (index j.succ))

def polyAt (p : Coeff) : Poly :=
  ⟨(U:Int)*(100004*p.a-100000*p.c),(U:Int)*100000*p.b,(U:Int)*200000*p.c⟩

structure Field where
  la : Quote
  lb : Quote
  ra : Quote
  rb : Quote

def Field.atZ (w : Field) (j : Seg) (z : Nat) (u v : Nat) : Coeff :=
  interpI 64 u
    (interpI 64 v (variableAt j w.la z) (variableAt j w.lb z))
    (interpI 64 v (variableAt j w.ra z) (variableAt j w.rb z))

structure Box where
  l : Nat
  r : Nat
  a : Nat
  b : Nat
  p : Nat
  q : Nat

structure EdgeData where
  ca : Nat
  cb : Nat
  sl : Nat
  sh : Nat
  p : Dir
  q : Dir
  rad : Nat

def lin (v : Nat) (x y : Int) := (64-(v:Int))*x + v*y

def EdgeData.frame (e : EdgeData) (d : Box) : Frame :=
  let c := (lin d.a e.ca e.cb).toNat
  let x := (lin d.p e.p.x e.q.x).toNat
  let x' := (lin d.q e.p.x e.q.x).toNat
  let y := (lin d.q e.p.y e.q.y).toNat
  let y' := (lin d.p e.p.y e.q.y).toNat
  ⟨c*(H/M)/64,x*H/(64*e.rad),(x'*H+(64*U-1))/(64*U),
    e.sl*(y*U/(64*e.rad)), e.sh*((y'+63)/64)⟩

def corner (w : Field) (j : Seg) (a : Shield.Lines) (z u v : Nat) :=
  let p := polyAt (w.atZ j z u v)
  let k : Int := ((R j:Int)-L j) * z * 100004 * 64 * 64
  positiveSide p k a && negative (opposite p) k a

def side (w : Field) (j : Seg) (d : Box) (f : Shield.Lines) (u v : Nat) :=
  corner w j f d.l u v && corner w j f d.r u v

def testBox (w : Field) (e : EdgeData) (j : Seg) (d : Box) :=
  let a := lines (e.frame d) d.l d.r
  decide (lin d.q e.p.x e.q.x < 0 ∨ lin d.p e.p.y e.q.y < 0) ||
    (side w j d a d.a d.p && side w j d a d.a d.q &&
     side w j d a d.b d.p && side w j d a d.b d.q)

def splitC (d : Box) (n : Nat) :=
  decide (n ≤ 24 ∧ 1 < d.b-d.a ∧ d.q-d.p ≤ d.b-d.a ∧ n%3 ≠ 0)
def splitT (d : Box) (n : Nat) :=
  decide (n ≤ 23 ∧ 1 < d.q-d.p ∧ n%3 ≠ 0)

def cover (w : Field) (e : EdgeData) (j : Seg) (d : Box) : Nat → Bool
  | 0 => false
  | n+1 =>
    if testBox w e j d then true
    else if splitC d n then
      let m := (d.a+d.b)/2
      cover w e j {d with b := m} n && cover w e j {d with a := m} n
    else if splitT d n then
      let m := (d.p+d.q)/2
      cover w e j {d with q := m} n && cover w e j {d with p := m} n
    else
      let m := (d.l+d.r)/2
      decide (d.l < m ∧ m < d.r) &&
      cover w e j {d with r := m} n && cover w e j {d with l := m} n

def prices (b : ByteArray) (d : Dir) : Quote :=
  let w := Majority.Packet.quoteAt b d.idx
  if d.flip then fun k => ⟨(w k).a,-(w k).b,(w k).c⟩ else w

def setup (a b : Model) (p q : Dir) : EdgeData :=
  ⟨a.bias,b.bias,min a.lower b.lower,max a.upper b.upper,p,q,max (normUp p) (normUp q)⟩

def surface (v w : ByteArray) (p q : Dir) : Field :=
  ⟨prices v p,prices v q,prices w p,prices w q⟩

def panel (a b : Model) (v w : ByteArray) (p q : Dir) :=
  let f := surface v w p q
  let e := setup a b p q
  (List.finRange 12).all fun j => cover f e j ⟨L j,R j,0,64,0,64⟩ 33

def protects (a b : Model) (g : Spec) (v w : String) :=
  walk (panel a b v.toUTF8 w.toUTF8) (extended g.tilts)

end N18.Majority.Fence
