import N18.Radial.ChartMidDocket
import N18.Radial.ChartMidTriangleProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (at4 save4 cache keep)
namespace Turbo
open Tape
variable {G : Layout} {t : ℕ}

def basis : Fuel.Basis :=
  ⟨cache (fun i => cache fun j => index8 (i,j)),cache (fun j => (frequency j:ℤ)^2),
   cache fun i => save4 fun s =>
    let L := layer i s
    ⟨cache L.slot,cache L.embed⟩⟩

def debit (b : Fuel.Basis) (V : Shelf.Fences G) (Y : Page G) (m : Quilt.Marks G)
    (dual : Bool) (B : Mat 88 (t+1)) (s : Fast.Pair) :=
  Pool.accumulate fun i =>
    let p := at4 (b.slots.get i) s
    Fuel.charge (at4 (Y.get i) s) (at4 (V.get i) s) (Fuel.terms b p dual B)
      (fun j k => m i j k s) p.globalRows

theorem debit_eq (V : Shelf.Fences G) (Y : Page G) (m : Quilt.Marks G)
    (dual : Bool) (B : Mat 88 (t+1)) :
    debit basis V Y m dual B = Tape.pageCost V Y m dual B := by
  funext s
  simp only [debit,basis,Fast.cache_ok,Fast.save4_ok,Fuel.charge_eq,Fuel.terms,
    Tape.pageCost,Tape.amounts]

end Turbo

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
