import N18.Radial.ChartTinyArchFjordRows
import N18.Radial.ChartTinyDeltaSurf
import N18.Radial.ChartFirstInlandMarkProof
import N18.Radial.ChartFirstInlandWind

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Fleet
open TinyNative.Delta.Quick

theorem ring_eq (n : ℕ) : Surf.ring n = arcs n := by
  rw [Surf.ring,Fleet.arcs_eq]
  split
  · next h => rw [h,Surf.ten]
  split
  · next h => rw [h,Surf.eleven]
  rfl

theorem surf_strip_eq (l : Corridor) : Surf.strip l = Quick.strip l := by
  simp only [Surf.strip,Quick.strip,ring_eq]

theorem surf_check_eq (s : ℚ) (x : TinyNative.Delta.Directed.Wind) (a : Values)
    (j n : ℕ) (qs : List Prism.Profile) :
    Surf.check s x a j n qs = Fjord.check s x a j n qs := by
  simp only [Surf.check,Fjord.check,Surf.precompute,Quick.precompute,
    funext surf_strip_eq,Mark.retainedClips_eq,Bounds.retainedClips_eq]

end Fleet

namespace Belt
variable (C : Belt) (κ : ℚ) (credit : Values) (qs : List Prism.Profile)

def surfProto :=
  let v := C.slab 0 0
  TinyNative.Thin.wind Native.table (lowPairs.map (Pole.Native.entry true))
    (outerPairs.map (Pole.Native.entry false)) (v.c₁/(7/100)) (v.c₂/(7/100))
    Pole.tariff Wing.capacity v.baseFrame v.books (corridors (fun _ => []))

theorem surfProto_eq : C.surfProto = C.vaneProto := by
  simp only [surfProto,TinyNative.Thin.wind_eq,vaneProto,Range.wind]

def surfChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Surf.check κ y credit s.steps s.turns qs) && surfChecks b x s.stop ss

def surfRows (a b : ℚ) (ss : List RunRow) := C.surfChecks κ credit qs b C.surfProto a ss

theorem surfChecks_eq (b : ℚ) (x : Directed.Wind) (a : ℚ) (ss : List RunRow) :
    C.surfChecks κ credit qs b x a ss = C.fjordChecks κ credit qs b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [surfChecks,fjordChecks,Fleet.surf_check_eq,ih]

end Belt

theorem Belt.surfRows_secured {C : Belt} {κ : ℚ} {credit : Values} {qs : List Prism.Profile}
    {a b : ℚ} {ss : List RunRow} (h : C.surfRows κ credit qs a b ss = true) :
    Secured C.pole C.l C.u a b := by
  rw [Belt.surfRows,Belt.surfProto_eq,Belt.surfChecks_eq] at h
  exact Belt.fjordRows_secured h
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
