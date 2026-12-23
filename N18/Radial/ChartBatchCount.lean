import N18.Radial.ChartBatchChoose

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


structure Quote where
  levels : ℕ
  prior : Ledger (levels+1)
  prices : Ledger (levels+1)
  gamma : ℕ
  upper : Bool

structure Count (n : ℕ) where
  booked : Ledger n
  spare : ℤ
  zero : ℤ
  gross : ℤ
  errors : ℤ

def Count.empty (n : ℕ) : Count n := ⟨Ledger.empty n,0,0,0,0⟩

namespace Quote
variable (Q : Quote)

def G := Pay.ratio Q.gamma
def part := splitAt Q.prior Q.G

def test (a : Atom) (s : Share (Fin (Q.levels+1))) :=
  if Q.upper then decide (0 ≤ a.demand) else
    decide (a.numerator s Q.prices.atKey ≤ a.demand*a.weight)

def add (B : Count (Q.levels+1)) (a : Atom) :=
  let s := Q.part a
  let charge := if Q.upper then a.spend s Q.prices.atKey Q.G else 0
  Count.mk (B.booked.update a s) (B.spare+a.spill) (B.zero+a.equator)
    (B.gross+charge) (B.errors+if Q.test a s then 0 else 1)

variable (L : Layout) (m : L.Sites → ℤ)

def offer : Pay.Offer L :=
  ⟨Q.levels,assignments (L:=L) m Q.prior Q.G,Q.prices.atKey,m⟩

def step (B : Count (Q.levels+1)) (p : L.Sites) :=
  Q.add B (make L m p)

def count := walk L (Q.step L m) (Count.empty (Q.levels+1))

theorem spare_eq : (Q.count L m).spare = extra L := by
  have h (u p) : (Q.step L m u p).spare = u.spare + excess L p :=
    congrArg (u.spare + ·) (Atom.spill_eq m p)
  exact (walk_sum L _ _ Count.spare _ h).trans (zero_add _)

theorem zero_eq : (Q.count L m).zero = zeroTotal L := by
  have h (u p) : (Q.step L m u p).zero = u.zero + zeroCharge L p :=
    congrArg (u.zero + ·) (Atom.equator_eq m p)
  exact (walk_sum L _ _ Count.zero _ h).trans (zero_add _)

theorem booked_eq : (Q.count L m).booked.atKey = allocation L (Q.offer L m).alloc := by
  funext j a
  let f (u : Count (Q.levels+1)) := u.booked.atKey j a
  let d (p : L.Sites) :=
    ((Q.offer L m).alloc p).allocate (L.weight57 p) j (L.featureWord p a)
  have h (u p) : f (Q.step L m u p) = f u + d p :=
    u.booked.update_get j m p a (Q.part (make L m p))
  have k := walk_sum L _ (Count.empty _) f d h
  rw [show f (Count.empty _) = 0 from Ledger.empty_get _ _,zero_add] at k
  exact k

end Quote
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
