import N18.Radial.ChartTinyArchSkiff

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Tide
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

namespace Mainsail
open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)

structure Test where
  path : Route
  steps : ℕ
  turns : ℕ
  plan : SprayCheck.Plan
  credit : Values
  profiles : List Prism.Profile

variable (fan : Fan) (C : Belt) (tiers : ℚ → List Test)

def run (v : Range) (x : Ready) (bundle : PairedRates.Bundle) (s : Test) :=
  let y := x.x.withRow v.baseFrame (corridors s.path)
  usable s.path && Skiff.fast fan bundle s.plan v y x.left x.right s.credit s.steps s.turns s.profiles

def scan (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) : ℚ → List ℚ → Bool
  | a,[] => decide (b ≤ a)
  | a,c::cs =>
    (tiers c).any (run fan (C.slab a c) x bundle) && scan b x bundle c cs

def solves (a b : ℚ) (ss : List ℚ) :=
  let x := prepare C
  scan fan C tiers b x (PairedRates.prepare x.x.desk.rates) a ss

theorem found_row {a b : ℚ} {ss : List ℚ} (h : solves fan C tiers a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ (t c : ℚ) (s : Test) (v : SprayCheck.Plan) (i : ℕ),
      found fan (C.slab t c) v s.credit s.profiles s.path i s.turns = true ∧ x ∈ Icc (t:ℝ) c := by
  induction ss generalizing a with
  | nil =>
    rw [solves,scan] at h
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons c cs ih =>
    rw [solves,scan] at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (c:ℝ) with e|e
    · obtain ⟨s,_,hs⟩ := List.any_eq_true.mp v
      rw [run] at hs
      obtain ⟨ok,hf⟩ := (Bool.and_eq_true ..).mp hs
      let y := (prepare C).x.withRow (C.slab a c).baseFrame (corridors s.path)
      obtain ⟨w,i,h⟩ := Skiff.motion fan (PairedRates.prepare (prepare C).x.desk.rates) s.plan (C.slab a c)
        y (prepare C).left (prepare C).right s.credit s.steps s.turns s.profiles
      rw [h,Dock.fast_eq] at hf
      refine ⟨a,c,s,w,i,?_,hx.1.le,e⟩
      rw [found,Bool.and_eq_true]
      refine ⟨ok,?_⟩
      unfold y at hf
      rw [prepare_eq] at hf
      exact hf
    exact ih g ⟨e,hx.2⟩

def verify (i j a b : ℕ) (ss : List ℚ) :=
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    solves fan (window i j false) tiers (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List ℚ}
    (h : verify fan tiers i j a b ss = true) : Done a b i j := by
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
  obtain ⟨l,c,s,_,_,pass,hx⟩ := found_row fan _ tiers test hD
  refine paid hp hq ht pass ?_ ?_ ?_ ?_ ?_ he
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

end Mainsail
end Tide

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
