import N18.Radial.ChartTinyArchMidpointVerify

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Range
open Cap.FastCheck

def center (v : Range) (credit : Values) (beta : Values) (ss : List Rank.Segment) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && TinyNative.Delta.Midpoint.Fast.check (v.desk P) credit n m z beta ss


theorem center_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Range} {P : Route} {n m : ℕ} {z credit : Values} {beta : Values} {ss : List Rank.Segment} (h : v.center credit beta ss P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Bridge.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.outer hp ht hq
  have hr : Bridge.t p ∈ Icc ((v.c₁/(7/100):ℚ):ℝ) ((v.c₂/(7/100):ℚ):ℝ) := by
    unfold bias at hc
    rw [Bridge.t]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Bank.both (Bridge.t p) outerPairs i j ≤ actual v.kernel i j :=
    bound_ok outerPairs hr
  have hn := Bank.both_nn (Bridge.bounds hp hq) ((Bool.and_eq_true _ _).mp outer_check).1
  rw [desk_eq,Fleet.center_check] at h
  obtain ⟨hs,hf⟩ := Fleet.center_verify (Q := Q) (v.setup hc hb) (v.prepared hp hq ht hi) ok
    (fun i j => (hn i j).trans (upper i j)) ((Bridge.needed_covariant hp hq).meas _) h
  exact by_trim_outer hp hq ht hs upper hf he

end Range

namespace Belt
variable (C : Belt) (credit : Values) (beta : Values) (segments : List Rank.Segment)

def centerRow (a : ℚ) (s : RunRow) :=
  usable s.path && TinyNative.Delta.Midpoint.Fast.check (C.desk a s) credit s.steps s.turns s.warm beta segments

theorem centerRow_eq (a : ℚ) (s : RunRow) :
    C.centerRow credit beta segments a s = (C.slab a s.stop).center credit beta segments s.path s.steps s.turns s.warm := rfl

def centerRowChecks (b : ℚ) (x : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && TinyNative.Delta.Midpoint.Fast.check y credit s.steps s.turns s.warm beta segments) && centerRowChecks b x s.stop ss

def centerRows (a b : ℚ) (ss : List RunRow) := C.centerRowChecks credit beta segments b C.proto a ss

theorem center_hit {a b : ℚ} {ss : List RunRow} (h : C.centerRows credit beta segments a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s, C.centerRow credit beta segments t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change (C.centerRow credit beta segments a s && C.centerRows credit beta segments s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

end Belt

theorem Belt.centerRows_secured {C : Belt} {credit : Values} {beta : Values} {segments : List Rank.Segment} {a b : ℚ} {ss : List RunRow} (h : C.centerRows credit beta segments a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,hv,hx⟩ := C.center_hit credit beta segments h hd
  rw [Belt.centerRow_eq] at hv
  refine Range.center_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]


end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
