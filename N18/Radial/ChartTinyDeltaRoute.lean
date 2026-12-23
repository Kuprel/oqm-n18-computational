import N18.Radial.ChartTinyDeltaRidge

namespace N18.Radial.TinyNative.Delta


structure Fence where
  l : Rat
  u : Rat
  n : Nat
  deriving Repr

def reaches (endY : Rat) : Rat → List Fence → Bool
  | l,[] => decide (endY ≤ l)
  | l,s::ss => decide (s.l = l ∧ l < s.u) && reaches endY s.u ss

structure Corridor where
  k : Kind
  b : Bool
  pos : Bool
  spans : List Fence

structure Parcel where
  b : BandData
  l : Rat
  u : Rat

def Corridor.parcels (G : Corridor) :=
  G.spans.flatMap fun s =>
    (List.range (2^s.n)).map fun j =>
      Parcel.mk ⟨G.k,G.b,G.pos,arc s.n j⟩ s.l s.u

def losses (D : Key → Node) (g : Base) (gs : List Corridor) :=
  (gs.flatMap Corridor.parcels).flatMap fun y => cutLoss D g y.b y.l y.u

def retained (D : Key → Node) (r : Rates) (g : Base) (p : Values) (gs : List Corridor) :=
  (gs.flatMap Corridor.parcels).flatMap fun y => retain D r g p y.b y.l y.u

def checkBlocks (bs : List Block) :=
  bs.all fun b => decide (0 ≤ b.low ∧ b.low ≤ b.high)

def checkCharge (p : Values) :=
  every fun i => decide (i.1.val = 0 ∨ 9 ≤ i.1.val → entry p i = 0)

end N18.Radial.TinyNative.Delta
