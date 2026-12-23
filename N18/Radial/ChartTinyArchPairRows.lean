import N18.Radial.ChartTinyArchPairRange

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Belt
variable (C : Belt) (credit : Values)

def twice (a : ℚ) (s : RunRow) :=
  (C.slab a s.stop).paired credit s.path s.steps s.turns s.warm

theorem twice_eq (a : ℚ) (s : RunRow) :
    C.twice credit a s = (C.slab a s.stop).paired credit s.path s.steps s.turns s.warm := rfl

def pairChecks (b : ℚ) (x : Desk) (w : Paired.Bounds) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && (decide (0 ≤ C.l ∧ C.u ≤ 7/100) &&
      Paired.check y w.low.read w.high.read credit s.steps s.turns s.warm)) && pairChecks b x w s.stop ss

def byPairs (a b : ℚ) (ss : List RunRow) :=
  let v := C.slab 0 0
  let w := v.trio
  C.pairChecks credit b (v.pairDesk w (fun _ => [])) w a ss

theorem paired_hit {a b : ℚ} {ss : List RunRow} (h : C.byPairs credit a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s, C.twice credit t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change (C.twice credit a s && C.byPairs credit s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

end Belt

theorem Belt.byPairs_secured {C : Belt} {credit : Values} {a b : ℚ} {ss : List RunRow} (h : C.byPairs credit a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,hv,hx⟩ := C.paired_hit credit h hd
  rw [Belt.twice_eq] at hv
  refine Range.paired_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]


end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
