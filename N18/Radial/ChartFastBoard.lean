import N18.Radial.ChartFastBid

namespace N18.Radial.Fast


structure Cache (n : Nat) (A : Type) where
  data : Array A
  size : data.size = n

@[noinline] def cache {n : Nat} {A : Type} (f : Fin n → A) : Cache n A :=
  ⟨Array.ofFn f,by simp⟩

@[inline] def Cache.get {n : Nat} {A : Type} (c : Cache n A) (i : Fin n) :=
  c.data[i.val]'(by rw [c.size];exact i.isLt)

structure Family {n : Nat} (T : Fin n → Type) where
  values : Cache n ((i : Fin n) × T i)
  backup : (i : Fin n) → T i

@[noinline] def keep {n : Nat} {T : Fin n → Type} (f : (i : Fin n) → T i) : Family T :=
  ⟨cache (fun i => ⟨i, f i⟩),f⟩

def Family.get {n : Nat} {T : Fin n → Type} (t : Family T) (i : Fin n) : T i :=
  let e := t.values.get i
  if h : e.fst = i then h ▸ e.snd else t.backup i

abbrev Six := Two (Cache 3 Int)
@[noinline] def keep6 (f : Slot → Int) : Six :=
  save2 fun b => cache fun j => f (b,j)

@[inline] def from6 (v : Six) (i : Slot) := (v.get i.1).get i.2

structure Direction where
  y : Word
  az : Six
  divisor : Int

structure Strip where
  first : Fin 22
  second : Fin 22
  left : Int
  right : Int
  nominal : Word

structure Latitude where
  z : Word
  l : Word
  total : Int
  group : Four Strip

def makeWeights (z : Latitude) (y : Direction) (g : Pair) : Weights :=
  let p := at4 z.group g
  let l := keep6 fun i => prodUp p.left (from6 y.az i)
  let r := keep6 fun i => prodUp p.right (from6 y.az i)
  ⟨p.first,p.second,from6 l,from6 r,max 1 (up (z.total*65536) y.divisor),p.nominal⟩

structure Guide where
  price : Cache 22 Int
  corner : Cache 22 Int

def Guide.site (d : Guide) (z : Latitude) (y : Direction) (g : Pair) :=
  makeSite (makeWeights z y g) (fun a => d.price.get a.1) (fun a => d.corner.get a.1)

structure Slice (c : Nat) where
  z : Word
  l : Word
  sites : Cache c (Four Site)

def assemble {c : Nat} (d : Guide) (z : Latitude) (y : Cache c Direction) : Slice c :=
  ⟨z.z,z.l,cache (fun j => save4 (d.site z (y.get j)))⟩

structure Board (r : Fin 13 → Nat) (c : Nat) where
  x : Cache c Word
  table : Family (fun i => Cache (r i) (Slice c))

def prepare {r : Fin 13 → Nat} {c : Nat} (d : Guide) (z : (i : Fin 13) → Fin (r i) → Latitude)
    (y : Fin c → Direction) : Board r c :=
  let a := cache y
  ⟨cache (fun k => (a.get k).y), keep fun i => cache fun j => assemble d (z i j) a⟩

end N18.Radial.Fast
