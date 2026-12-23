import N18.Radial.ChartFit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

structure Offer where
  levels : ℕ
  alloc : L.Sites → Share (Fin (levels+1))
  prices : Fin (levels+1) → Bank.Axis → ℤ
  demand : L.Sites → ℤ

namespace Offer
variable {L} (O : Offer L) (A : ArrayK) (u : ℕ)

def ready := Controls L A (quantize u) O.alloc O.prices

def enough := ∀ p, numerator L O.alloc O.prices p ≤ O.demand p * L.weight57 p

def tested (s l g : ℕ) :=
  (∀ p, 0 ≤ O.demand p) ∧
    fits s l g (total L O.alloc O.prices (ratio g) O.demand) = true

def atSite (p : L.Sites) := real (O.demand p)
def scaled (p : L.Sites) := O.atSite p * L.weight p

variable {A} {r : ℝ} {ps : List Patch} (h : Matrix A r ps)

include h
theorem under (c : O.ready A u) (e : O.enough) :
    Under L.columns L.payload (Mesh.rad u) r ps O.scaled :=
  ceiling L A (quantize u) O.alloc O.prices h (quantize_ok u) c O.demand e

theorem over (c : O.ready A u) {s l g : ℕ} (e : O.tested s l g) :
    Over L.columns L.payload (Mesh.rad l-Layout.sizeError (Mesh.rad s)) (Mesh.rad u) r ps O.scaled :=
  budget L O.alloc O.prices A (quantize u) h (quantize_ok u) c (ratio_ok g)
    (by unfold Mesh.rad; positivity) O.demand e.1 (fits_ok e.2)

end Offer
end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
