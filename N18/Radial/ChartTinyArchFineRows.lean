import N18.Radial.ChartTinyArchFineFund

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace FineCheck

open First.Inland.Arch (window)
open Latitude.Dawn (Done)

set_option maxRecDepth 6000
set_option maxHeartbeats 550000

variable (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def proto (C : Belt) := Bay.wind (C.slab 0 0) fun _ => []

def scan (b : ℚ) (x : TinyNative.Delta.Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && check ν (C.slab a s.stop) y credit s.steps s.turns qs) && scan b x s.stop ss

def rows (a b : ℚ) (ss : List RunRow) := scan C ν credit qs b (proto C) a ss

theorem hit {a b : ℚ} {ss : List RunRow} (h : rows C ν credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ (t : ℚ) (s : RunRow), found (C.slab t s.stop) ν credit qs s.path s.steps s.turns = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change ((usable s.path && check ν (C.slab a s.stop) (Bay.wind (C.slab a s.stop) s.path) credit s.steps s.turns qs) &&
      rows C ν credit qs s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000) &&
    rows (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
    (h : verify ν credit qs i j a b ss = true) : Done a b i j := by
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
  obtain ⟨l,s,pass,hx⟩ := hit _ ν credit qs test hD
  refine paid hp hq ht pass ?_ ?_ ?_ he
  · simpa only [Belt.slab,window,rad,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using hc
  · simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    unfold depth at hx
    constructor <;> linarith only [hx.1,hx.2]
  · change false = true ↔ 99/100 ≤ t
    have k : (b:ℝ) ≤ 990000 := by exact_mod_cast u
    unfold rad at tr
    exact ⟨by simp,fun q => by linarith only [k,tr,q]⟩

end FineCheck
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
