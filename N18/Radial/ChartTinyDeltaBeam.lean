import N18.Radial.ChartTinyDeltaRate

namespace N18.Radial.TinyNative.Delta


structure Beam where
  slope : Rat
  bias : Rat

namespace Beam

def atY (L : Beam) (y : Rat) := L.slope*y+L.bias

def block (L : Beam) (e : Envelope) (l u : Rat) : Block :=
  ⟨e,L.atY l,L.atY u,1⟩

def best (a b : Beam) (l u : Rat) :=
  if 0 ≤ b.atY l ∧ (a.atY l < 0 ∨ a.atY l+a.atY u ≤ b.atY l+b.atY u) then b else a

def boundary (s v l u : Rat) : Beam :=
  ⟨s,v*(if 0 ≤ v then l else u)⟩

/-- Supporting lines of the discounted northern demand. -/
def north (l u z₀ z₁ c a b D : Rat) : Beam :=
  let h := min a b
  let x := boundary a (a*c-D) z₀ z₁
  let y := boundary (a-h) ((a+h)*c-D) z₀ z₁
  let t := best x y l u
  if 0 < c ∧ a*c ≤ D ∧ D ≤ (a+h)*c then best t ⟨2*a-D/c,0⟩ l u else t

end Beam

def basic (g : Base) := max 0 (rat g.c.a)

def assess (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (b : BandData) (l u : Rat) : Block :=
  let P := sweepAt g b l u
  let z := rat P.z.a
  let e := P.mask D g b l u
  let v := debit D e p z
  let L := Beam.north l u z (rat P.z.b) (basic g) (lead r g b l u) (follow r g b l u) v
  L.block e l u

end N18.Radial.TinyNative.Delta
