import N18.Radial.ChartPeelExtent
import N18.Radial.ChartTinyNodal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


variable {Q : Scenario} {K : Rates} {m z w v u : Axis → ℝ}

/-- A bound also applies when an earlier step has already ruled out
part of the original sublevel set. -/
def Ceiling (K : Rates) (Q : Scenario) (m : Axis → ℝ) : Prop :=
  ∀ A, Obstruction K Q.f A → ∀ i, masses A i ≤ m i

theorem Ceiling.shrink (prev : Ceiling K Q m) (price : Upper K m v)
    (h : ∀ i, w i ≥ m i ∨ Major (sublevel inside Q.f v) (mark i) (w i)) :
    Ceiling K Q w := by
  intro A a i
  rcases h i with p|p
  · exact (prev A a i).trans p
  exact p.masses a.meas fun x hx hr => ⟨hr,a.restrictTo (price.bound a (prev A a)) hx⟩

theorem Ceiling.step (prev : Ceiling K Q m) (price : Upper K m v)
    (h : Charges (sublevel inside Q.f v) z) :
    Ceiling K Q (fun i => min (m i) (z i)) := by
  have b : Ceiling K Q z := prev.shrink price (fun i => Or.inr (h i))
  exact fun A a i => le_min (prev A a i) (b A a i)

theorem Ceiling.finish (prev : Ceiling K Q m) (price : Upper K m v)
    (pay : Upper (direct K) m u)
    (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    (cut : ∀ x, Interior x.1.1 → Q.f x ≤ bill mark v x → bill mark u x ≤ Q.f x)
    (A) (a : Obstruction K Q.f A) : False :=
  Reduction.reject (.finish price pay cut) a hs hz Q.integ (prev A a)

theorem paid_other (v : Axis → ℝ) (hv : ∀ i, partner i → v i = 0)
    {x : Table} (hn : ¬primary x) : bill mark v x ≤ Q.f x := by
  rw [bill_partner hv hn]
  exact Q.nonneg x

theorem paid_north {R : Frame} (hr : Interior R) {a : ℝ}
    (ha : 0 ≤ a) (rate : ∀ b, a ≤ Q.T.rate .axis R b Q.P Q.step)
    (fee : ∀ i, 0 < tent i R → tone u R i ≤ (2*a*Q.T.c) * (level i:ℝ)) :
    bill mark u (Offers.northTag R) ≤ Q.f (Offers.northTag R) := by
  have f := Q.T.flat_le .axis R true hr Q.P Q.nz ha rate
  rw [Q.T.north_offset, Q.T.north_radius, ← Q.price hr] at f
  refine (primary_rate fee).trans (le_trans ?_ f)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
  exact le_of_eq (by ring)

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball
