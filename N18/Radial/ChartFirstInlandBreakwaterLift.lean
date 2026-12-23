import N18.Radial.ChartFirstInlandBreakwaterRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers

open Tiny.Arch
open Tiny.Pole N18.Radial.TinyNative.Delta

namespace Breakwater
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)
variable (fan : Fan) (C : Belt) (credit : Values) (qs : List Prism.Profile)

theorem found_row {a b : ℚ} {ss : List RunRow} (h : solves fan C credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ (t : ℚ) (s : RunRow), found fan (C.slab t s.stop) credit qs s.path s.steps s.turns = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    rw [Breakwater.nil] at h
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    rw [Breakwater.cons] at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    solves fan (window i j false) credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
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

end Breakwater

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball
