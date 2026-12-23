import N18.Radial.ChartTinyArchRiseConclude

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Ribbon (Fan)
open Cap.FastCheck Threshold
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

def found (fan : Fan) (v : Range) (route : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)
    (P : Route) (n m : ℕ) :=
  usable P && check fan route v (Bay.wind v P) credit n m qs

theorem paid {fan : Fan} {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {route : SprayCheck.Plan} {v : Range} {P : Route} {n m : ℕ} {credit : Values}
    {qs : List Prism.Profile} (h : found fan v route credit qs P n m = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Arch.Orbit.averaged (Bank.both (interpolation p) highPairs) i j ≤ actual (Bay.orbit v) i j :=
    Arch.Orbit.bound_ok highPairs hr
  have hn := Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1
  rw [Bay.wind_eq] at h
  have hf := conclude (fan := fan) (Q := Q) (box := v) (v.setup hc hb)
    (FineCheck.sameFirst v) (FineCheck.sameSecond v) (Floe.pick_half (T := Q.T) (v := v) hc hb) (First.Inland.Arch.prepared v hp hq ht hi) ok
    hn ((demand_covariant hp hq).meas _) (Arch.Directed.bound_ok highPairs hr)
    (Cap.FastCheck.bound_ok highPairs hr) upper h
  exact by_trim_inner hp hq ht (fun _ _ => add_comm _ _) (fun _ _ => le_rfl) hf he


open Quick
open First.Inland.Arch (window)
open Latitude.Dawn (Done)

set_option maxRecDepth 6000
set_option maxHeartbeats 550000

variable (fan : Fan) (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def proto (C : Belt) := Bay.wind (C.slab 0 0) fun _ => []

def scan (b : ℚ) (x : TinyNative.Delta.Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && check fan ν (C.slab a s.stop) y credit s.steps s.turns qs) && scan b x s.stop ss

def solves (a b : ℚ) (ss : List RunRow) := scan fan C ν credit qs b (proto C) a ss

theorem found_row {a b : ℚ} {ss : List RunRow} (h : solves fan C ν credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ (t : ℚ) (s : RunRow), found fan (C.slab t s.stop) ν credit qs s.path s.steps s.turns = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change ((usable s.path && check fan ν (C.slab a s.stop) (Bay.wind (C.slab a s.stop) s.path) credit s.steps s.turns qs) &&
      solves fan C ν credit qs s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

def verifySlow (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000) &&
    solves fan (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem liftSlow {i j a b : ℕ} {ss : List RunRow}
    (h : verifySlow fan ν credit qs i j a b ss = true) : Done a b i j := by
  intro p t E hp hq ht hi hc he
  obtain ⟨v,test⟩ := (Bool.and_eq_true ..).mp h
  have u : b ≤ 990000 := of_decide_eq_true v
  have tr : t < rad b := hi.2.resolve_right (show b ≠ 1000000 by omega)
  have tl : rad a ≤ t := hi.1.1
  have hD : depth t ∈ Ioc ((1000000-(b:ℚ):ℚ):ℝ) ((1000000-(a:ℚ):ℚ):ℝ) := by
    push_cast
    unfold rad at tl tr
    unfold depth
    constructor <;> linarith only [tl,tr]
  obtain ⟨l,s,pass,hx⟩ := found_row fan _ ν credit qs test hD
  refine paid hp hq ht pass ?_ ?_ ?_ he
  · simpa only [Belt.slab,window,rad,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using hc
  · simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    unfold depth at hx
    constructor <;> linarith only [hx.1,hx.2]
  · change false = true ↔ 99/100 ≤ t
    have k : (b:ℝ) ≤ 990000 := by exact_mod_cast u
    unfold rad at tr
    exact ⟨by simp,fun q => by linarith only [k,tr,q]⟩


open Quick
open First.Inland.Arch (window)
open Latitude.Dawn (Done)
variable (fan : Fan) (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def fScan (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (bundle : PairedRates.Bundle) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && fast fan bundle ν (C.slab a s.stop) y credit s.steps s.turns qs) && fScan b x bundle s.stop ss

def fRows (a b : ℚ) (ss : List RunRow) :=
  let x := proto C
  fScan fan C ν credit qs b x (PairedRates.prepare x.desk.rates) a ss

theorem fScan_eq (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (a : ℚ) (ss : List RunRow) :
    fScan fan C ν credit qs b x (PairedRates.prepare x.desk.rates) a ss = scan fan C ν credit qs b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    simp only [fScan,scan,ih]
    let f := C.slab a s.stop
    let y := x.withRow f.baseFrame (corridors s.path)
    have he : fast fan (PairedRates.prepare x.desk.rates) ν f y credit s.steps s.turns qs =
        check fan ν f y credit s.steps s.turns qs :=
      fast_eq fan ν f y credit s.steps s.turns qs
    rw [he]

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000) &&
    fRows fan (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
    (h : verify fan ν credit qs i j a b ss = true) : Done a b i j := by

  apply liftSlow fan ν credit qs
  simpa only [verify,verifySlow,fRows,solves,fScan_eq] using h

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
