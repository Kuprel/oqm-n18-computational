import N18.Radial.ChartTinyCoastPaid
import N18.Radial.ChartTinyNativePilot

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (full capacity)
open Wing.FastCheck (arc)
open Pole.Native

def pilot (L U : ℚ) (J : Job) :=
  targets L U J.G && (full J.Γ && TinyNative.Ridge.pilot Pole.Native.table
    (lowPairs.map (Pole.Native.entry true)) (outerPairs.map (Pole.Native.entry false))
    (L/(7/100)) (U/(7/100)) (FastCheck.guide J.G)
    (book Records.polar) (book Records.outer)
    (Ring.all.map (arc J.Γ)) tariff capacity J.w J.n)

theorem exists_bids {L U : ℚ} {J : Job} (h : pilot L U J = true) :
    ∃ p, check L U { J with p := p } = true := by
  let d := TinyNative.stash Pole.Native.table
  let m := TinyNative.Cap.board d.val (lowPairs.map (Pole.Native.entry true))
    (outerPairs.map (Pole.Native.entry false)) (L/(7/100)) (U/(7/100))
  let k := TinyNative.stash capacity
  let w := TinyNative.stash J.w
  let b := TinyNative.Ridge.build d.val (FastCheck.guide J.G) (book Records.polar)
    (book Records.outer) (Ring.all.map (arc J.Γ))
  let q := TinyNative.Swift.sweep (TinyNative.stash tariff).val m.read k.val J.n b
  let p := TinyNative.Ridge.pricesFor m.read w.val k.val q
  refine ⟨p.val,?_⟩
  change (targets L U J.G && (full J.Γ &&
    (TinyNative.Wing.allowed d.val m.read && TinyNative.Ridge.finishTest m.read
      (TinyNative.stash p.val).val w.val k.val q))) = true
  rw [stash_eq p.val]
  exact h

theorem paid_pilot {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) (hp' : 53/100 ≤ p)
    {L U : ℚ} {J : Job} (h : pilot L U J = true)
    (hc : bias p ∈ Icc (L:ℝ) U) (hb : 1-(J.G.r:ℝ)^2/2 ≤ t)
    {E : Set Frame} (he : Shape E) : Bridge.paid hp hq ht E := by
  obtain ⟨_,h⟩ := exists_bids h
  exact outer_paid hp hq ht hp' h hc hb he

end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
