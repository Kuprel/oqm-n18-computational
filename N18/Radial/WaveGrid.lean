import N18.Radial.WavePrices

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

deriving instance DecidableEq for Node

def nodes : Fin 9 → Node := ![
  ⟨0,0,51/1000⟩, ⟨0,51/1000,19/200⟩, ⟨51/1000,19/200,31/200⟩,
  ⟨19/200,31/200,23/100⟩, ⟨31/200,23/100,7/20⟩, ⟨23/100,7/20,11/20⟩,
  ⟨7/20,11/20,81/100⟩, ⟨11/20,81/100,1⟩, ⟨81/100,1,1⟩]

abbrev Vector9 := Fin 9 → Fin 7 → ℝ

def fits (q : Patch) : Bool := decide
  ((∃ i, nodes i = q.u) ∧ ((true,true) = (q.straight,q.positive) → ∃ i, nodes i = q.v))

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000 in
theorem small_grid : lowPairs.all fits = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem large_grid : highPairs.all fits = true := by decide +kernel

theorem nodes_ok : ∀ i, (nodes i).valid = true := by decide +kernel

def collect (E : Set Frame) : Vector9 := fun i => (nodes i).coord E

def supported (M N : Moments) := ∀ i, M (nodes i) = N (nodes i)

theorem price_congr {ps : List Patch} (hp : ps.all fits = true) (k : Bool)
    {M N : Moments} (h : supported M N) (x : Table) :
    price k M ps x = price k N ps x := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨i,hi⟩ := (of_decide_eq_true hp.1).1
    have hm : M q.u = N q.u := hi ▸ h i
    simp only [price,Patch.value,hm,ih hp.2]

theorem price_on_grid (p : ℝ) {M N : Moments} (h : supported M N) :
    quoteAt p M = quoteAt p N := by
  funext x
  rw [quoteAt,quoteAt,price_congr small_grid true h,price_congr large_grid false h]

end Offers

end
end N18.Interpolation.LabelLaw.Ball
