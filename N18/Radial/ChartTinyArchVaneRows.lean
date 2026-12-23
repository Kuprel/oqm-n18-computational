import N18.Radial.ChartTinyArchVaneVerify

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


def vaneKernel (v : Range) := Directed.rawAt outerPairs (v.c₁/(7/100)) (v.c₂/(7/100))

def wind (v : Range) (P : Route) : Directed.Wind :=
  TinyNative.Delta.Directed.wind Native.table (lowPairs.map (Pole.Native.entry true))
    (outerPairs.map (Pole.Native.entry false)) (v.c₁/(7/100)) (v.c₂/(7/100))
    Pole.tariff Wing.capacity v.baseFrame v.books (corridors P)

theorem wind_eq (v : Range) (P : Route) :
    v.wind P = ⟨v.vaneKernel,v.kernel,boardDesk v.spinKernel v.baseFrame v.books P⟩ := by
  simp only [wind,TinyNative.Delta.Directed.wind,vaneKernel,Directed.rawAt,
    TinyNative.Delta.Directed.raw,kernel,board,TinyNative.Cap.board,spinKernel,
    Arch.Orbit.kernelAt,TinyNative.Delta.Orbit.board,Native.stash_eq,boardDesk]

def vane (v : Range) (credit : Values) (beta : Values) (ss : List Rank.Segment) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && Directed.check (v.wind P) credit n m z beta ss


theorem vane_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Range} {P : Route} {n m : ℕ} {z credit : Values} {beta : Values} {ss : List Rank.Segment} (h : v.vane credit beta ss P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Bridge.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.outer hp ht hq
  have hr : Bridge.t p ∈ Icc ((v.c₁/(7/100):ℚ):ℝ) ((v.c₂/(7/100):ℚ):ℝ) := by
    unfold bias at hc
    rw [Bridge.t]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Arch.Orbit.averaged (Bank.both (Bridge.t p) outerPairs) i j ≤ actual v.spinKernel i j :=
    Arch.Orbit.bound_ok outerPairs hr
  have hn := Bank.both_nn (Bridge.bounds hp hq) ((Bool.and_eq_true _ _).mp outer_check).1
  rw [wind_eq] at h
  have hf := Directed.verify (Q := Q) (v.setup hc hb) (v.prepared hp hq ht hi) ok
    hn ((Bridge.needed_covariant hp hq).meas _) (Directed.bound_ok outerPairs hr)
    (bound_ok outerPairs hr) upper h
  exact by_trim_outer hp hq ht (fun _ _ => add_comm _ _) (fun _ _ => le_rfl) hf he

end Range

namespace Belt
variable (C : Belt) (credit : Values) (beta : Values) (segments : List Rank.Segment)

def vaneProto := (C.slab 0 0).wind (fun _ => [])

def windAt (a : ℚ) (s : RunRow) := C.vaneProto.withRow
  (C.slab a s.stop).baseFrame (corridors s.path)

def vaneRow (a : ℚ) (s : RunRow) :=
  usable s.path && Directed.check (C.windAt a s) credit s.steps s.turns s.warm beta segments

theorem vaneRow_eq (a : ℚ) (s : RunRow) :
    C.vaneRow credit beta segments a s = (C.slab a s.stop).vane credit beta segments s.path s.steps s.turns s.warm := rfl

def vaneRowChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Directed.check y credit s.steps s.turns s.warm beta segments) && vaneRowChecks b x s.stop ss

def vaneRows (a b : ℚ) (ss : List RunRow) := C.vaneRowChecks credit beta segments b C.vaneProto a ss

theorem vane_hit {a b : ℚ} {ss : List RunRow} (h : C.vaneRows credit beta segments a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s, C.vaneRow credit beta segments t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change (C.vaneRow credit beta segments a s && C.vaneRows credit beta segments s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

end Belt

theorem Belt.vaneRows_secured {C : Belt} {credit : Values} {beta : Values} {segments : List Rank.Segment} {a b : ℚ} {ss : List RunRow} (h : C.vaneRows credit beta segments a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,hv,hx⟩ := C.vane_hit credit beta segments h hd
  rw [Belt.vaneRow_eq] at hv
  refine Range.vane_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]


end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
