import N18.Radial.ChartFirstInlandTrussLift

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers

open Tiny.Arch
open Tiny.Pole N18.Radial.TinyNative.Delta

namespace AdaptiveTruss
open Truss (found swift)
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)

open Tiny.Arch.Tide (Ready)

variable (fan : Fan) (C : Belt) (credit : Values) (qs : List Tack.Choice)

abbrev RouteCheck := RunRow × List RunRow

def scan (b : ℚ) (x : Ready) (A B : Cells) (bundle : PairedRates.Bundle) : ℚ → List RouteCheck → Bool
  | a,[] => decide (b ≤ a)
  | a,v::ss =>
    let s := v.1
    let y := x.x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    let ok := usable s.path && swift fan bundle (C.slab a s.stop) y x.left x.right A B credit s.steps s.turns qs
    (ok || Truss.scan fan C credit qs s.stop x A B bundle a v.2) &&
      scan b x A B bundle s.stop ss

def solves (a b : ℚ) (ss : List RouteCheck) :=
  let x := Tiny.Arch.Tide.prepare C
  let r := (Crosswind.cache C).2
  scan fan C credit qs b x r.low.read r.high.read (PairedRates.prepare x.x.desk.rates) a ss

theorem cons (a b : ℚ) (s : RouteCheck) (ss : List RouteCheck) :
    solves fan C credit qs a b (s::ss) =
      ((found fan (C.slab a s.1.stop) credit qs s.1.path s.1.steps s.1.turns ||
          Truss.solves fan C credit qs a s.1.stop s.2) &&
        solves fan C credit qs s.1.stop b ss) := by
  simp only [solves,Truss.solves,Tiny.Arch.Tide.prepare_eq,scan,Truss.swift_eq,Crosswind.cache_low,Crosswind.cache_high]
  rfl

theorem nil (a b : ℚ) :
    solves fan C credit qs a b [] = decide (b ≤ a) := by
  simp only [solves,scan]

theorem found_row {a b : ℚ} {ss : List RouteCheck} (h : solves fan C credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ (t : ℚ) (s : RunRow), found fan (C.slab t s.stop) credit qs s.path s.steps s.turns = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    rw [AdaptiveTruss.nil] at h
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    rw [AdaptiveTruss.cons] at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.1.stop:ℝ) with e|e
    · rcases (Bool.or_eq_true ..).mp v with w|w
      · exact ⟨a,s.1,w,hx.1.le,e⟩
      exact Truss.found_row fan C credit qs w ⟨hx.1,e⟩
    exact ih g ⟨e,hx.2⟩

def verify (i j a b : ℕ) (ss : List RouteCheck) :=
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    solves fan (window i j false) credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RouteCheck}
    (h : verify fan credit qs i j a b ss = true) : Done a b i j := by
  intro p t E hp hq ht hi hc he
  obtain ⟨v,test⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨u,w⟩ : b ≤ 990000 ∧ j ≤ 60000 := of_decide_eq_true v
  have tr : t < rad b := hi.2.resolve_right (show b ≠ 1000000 by omega)
  have tl : rad a ≤ t := hi.1.1
  have hD : depth t ∈ Ioc ((1000000-(b:ℚ):ℚ):ℝ) ((1000000-(a:ℚ):ℚ):ℝ) := by
    push_cast
    unfold rad at tl tr
    unfold depth
    constructor <;> linarith only [tl,tr]
  obtain ⟨l,s,pass,hx⟩ := found_row fan _ credit qs test hD
  refine Truss.paid hp hq ht pass ?_ ?_ ?_ ?_ ?_ he
  · change 0 ≤ (i:ℚ)/1000000
    positivity
  · change (j:ℚ)/1000000 ≤ 3/50
    have e : (j:ℚ) ≤ 60000 := by exact_mod_cast w
    linarith only [e]
  · simpa only [Belt.slab,window,rad,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using hc
  · simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    unfold depth at hx
    constructor <;> linarith only [hx.1,hx.2]
  · change false = true ↔ 99/100 ≤ t
    have k : (b:ℝ) ≤ 990000 := by exact_mod_cast u
    unfold rad at tr
    exact ⟨by simp,fun q => by linarith only [k,tr,q]⟩

end AdaptiveTruss

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball
