import N18.Radial.ChartTinyArchFaster
import N18.Radial.ChartTinyArchCruise

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Belt
variable (C : Belt)

def trust (a : ℚ) (s : RunRow) :=
  usable s.path && Quick.speeding (C.desk a s) s.steps s.turns s.warm

theorem trust_eq (a : ℚ) (s : RunRow) :
    C.trust a s = (C.slab a s.stop).fast s.path s.steps s.turns s.warm := rfl

def fastChecks (b : ℚ) (x : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && Quick.speeding y s.steps s.turns s.warm) && fastChecks b x s.stop ss

def faster (a b : ℚ) (ss : List RunRow) := C.fastChecks b C.proto a ss

theorem findRow {a b : ℚ} {ss : List RunRow} (h : C.faster a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s, C.trust t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change (C.trust a s && C.faster s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

end Belt

theorem Belt.faster_secured {C : Belt} {a b : ℚ} {ss : List RunRow} (h : C.faster a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,hv,hx⟩ := C.findRow h hd
  rw [Belt.trust_eq] at hv
  refine Range.fast_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]


end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
