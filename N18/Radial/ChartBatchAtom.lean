import N18.Radial.ChartSparse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


structure Atom where
  first : Fin 22
  second : Fin 22
  low : Slot → ℤ
  high : Slot → ℤ
  weight : ℤ
  nominal : Interval
  demand : ℤ

def make (L : Layout) (m : L.Sites → ℤ) (p : L.Sites) : Atom :=
  ⟨L.first p,L.second p,L.lowerWord p,L.upperWord p,L.weight57 p,nominalAt L p,m p⟩

namespace Atom

def dot (a : Atom) := sparse a.first a.second a.low a.high

def spill (a : Atom) := prodUp a.weight (positive (a.dot dWord-a.nominal.a))

def equator (a : Atom) := prodUp a.weight (a.dot zWord)

def numerator (a : Atom) {R : Type} (s : Share R) (V : R → Axis → ℤ) :=
  a.dot (V s.lo)*s.n + a.dot (V s.hi)*(a.weight-s.n)

def spend (a : Atom) {R : Type} (s : Share R) (V : R → Axis → ℤ) (G : Interval) :=
  max (a.demand*a.weight) (a.numerator s V + (G.mul a.nominal).b*a.weight)

variable {L : Layout} (m : L.Sites → ℤ) (p : L.Sites)

theorem dot_eq (w : Axis → ℤ) : (make L m p).dot w = dotWord L p w := sparse_ok L p w

theorem spill_eq : (make L m p).spill = excess L p := by
  rw [spill,dot_eq]
  rfl

theorem equator_eq : (make L m p).equator = zeroCharge L p := by
  rw [equator,dot_eq]
  rfl

variable {R : Type} (S : L.Sites → Share R) (V : R → Axis → ℤ)

theorem numerator_eq : (make L m p).numerator (S p) V = Pay.numerator L S V p := by
  rw [numerator,dot_eq,dot_eq]
  rfl

theorem spend_eq (G : Interval) :
    (make L m p).spend (S p) V G = Pay.spend L S V G m p := by
  rw [spend,numerator_eq]
  rfl

end Atom
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
