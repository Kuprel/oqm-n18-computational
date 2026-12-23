import N18.Radial.ChartTinyArchFoamRange

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace FoamCheck
open Quick

def chosen (κ : ℚ) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (q : Prism.Profile) :=
  let d := x.desk
  let H := (Foam.board κ d.nodes x.raw d.kernel).read
  let ts := Quick.precompute d
  let p := (Shade.prepay x ts).funded (contract H a)
  let vs := Lumen.stock d p ts
  let y := Upfront.late (contract H a)
  let ys := Sail.trim y ((Incremental.retainedClips d j vs).map Clip.decode)
  let w := Sail.steps H a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  Prism.diagonal H w r q.base

theorem check_sound {κ : ℚ} {x : TinyNative.Delta.Directed.Wind} {a : Values} {j n : ℕ}
    {qs : List Prism.Profile} (h : Foam.check κ x a j n qs = true) :
    ∃ q : Prism.Profile, ∃ b, Light.foamCheck κ x a j n q.warm b q.pieces = true := by
  simp only [Foam.check,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨⟨h,r⟩,q,_,e⟩ := h
  refine ⟨q,chosen κ x a j n q,?_⟩
  simp only [Light.foamCheck,Upfront.fastValid,Midpoint.Fast.ready,Bool.and_eq_true,chosen]
  simp only [Prism.test,Bool.and_eq_true] at e
  exact ⟨h,r,e⟩

end FoamCheck

namespace Belt
variable (C : Belt) (κ : ℚ) (credit : Values) (qs : List Prism.Profile)

def foamChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Foam.check κ y credit s.steps s.turns qs) && foamChecks b x s.stop ss

def foamRows (a b : ℚ) (ss : List RunRow) := C.foamChecks κ credit qs b C.vaneProto a ss

theorem foam_hit {a b : ℚ} {ss : List RunRow} (h : C.foamRows κ credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s b ps, C.foamRow κ credit b ps t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change ((usable s.path && Foam.check κ (C.windAt a s) credit s.steps s.turns qs) && C.foamRows κ credit qs s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · obtain ⟨u,d⟩ := (Bool.and_eq_true ..).mp v
      obtain ⟨q,b,g⟩ := FoamCheck.check_sound d
      exact ⟨a,{ s with warm := q.warm },b,q.pieces,(Bool.and_eq_true ..).mpr ⟨u,g⟩,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

end Belt

theorem Belt.foamRows_secured {C : Belt} {κ : ℚ} {credit : Values} {qs : List Prism.Profile} {a b : ℚ} {ss : List RunRow} (h : C.foamRows κ credit qs a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,b',ps,hv,hx⟩ := C.foam_hit κ credit qs h hd
  rw [Belt.foamRow_eq] at hv
  refine Range.foam_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]




end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
