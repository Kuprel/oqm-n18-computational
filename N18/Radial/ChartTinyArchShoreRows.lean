import N18.Radial.ChartTinyArchShoreRange

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace ShoreCheck
open Quick

theorem rows_eq (s : ℚ) (d : Desk) (p : Arch.Directed.Pair) (ts : List Sky.Tile) :
    Jet.rows s d p ts = Pier.rows s d p ts := by
  simp only [Jet.rows,Pier.rows,Jet.retain,Pier.retain,Quotes.toll_eq]

def chosen (κ : ℚ) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (q : Prism.Profile) :=
  let d := x.desk
  let H := (Shore.board κ d.nodes x.raw d.kernel).read
  let ts := Quick.precompute d
  let p := (Shade.prepay x ts).funded (contract H a)
  let vs := Berth.stock d p ts
  let y := Upfront.late (contract H a)
  let ys := Sail.trim y ((Quick.retainedClips d j vs).map Clip.decode)
  let w := Sail.steps H a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  Prism.diagonal H w r q.base

theorem check_sound {κ : ℚ} {x : TinyNative.Delta.Directed.Wind} {a : Values} {j n : ℕ}
    {qs : List Prism.Profile} (h : Shore.check κ x a j n qs = true) :
    ∃ q : Prism.Profile, ∃ b, Berth.shoreCheck κ x a j n q.warm b q.pieces = true := by
  simp only [Shore.check,rows_eq,Port.front_eq,Sky.prepare_eq,Berth.stock_eq,Berth.tested_eq,
    Bounds.retainedClips_eq,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨⟨h,r⟩,q,_,e⟩ := h
  refine ⟨q,chosen κ x a j n q,?_⟩
  simp only [Berth.shoreCheck,Upfront.fastValid,Midpoint.Fast.ready,Bool.and_eq_true,chosen,
    Incremental.retainedClips_eq]
  simp only [Prism.test,Bool.and_eq_true] at e
  exact ⟨h,r,e⟩

end ShoreCheck

namespace Belt
variable (C : Belt) (κ : ℚ) (credit : Values) (qs : List Prism.Profile)

def shoreChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Shore.check κ y credit s.steps s.turns qs) && shoreChecks b x s.stop ss

def shoreRows (a b : ℚ) (ss : List RunRow) := C.shoreChecks κ credit qs b C.vaneProto a ss

theorem shore_hit {a b : ℚ} {ss : List RunRow} (h : C.shoreRows κ credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s b ps, C.shoreRow κ credit b ps t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change ((usable s.path && Shore.check κ (C.windAt a s) credit s.steps s.turns qs) && C.shoreRows κ credit qs s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · obtain ⟨u,d⟩ := (Bool.and_eq_true ..).mp v
      obtain ⟨q,b,g⟩ := ShoreCheck.check_sound d
      exact ⟨a,{ s with warm := q.warm },b,q.pieces,(Bool.and_eq_true ..).mpr ⟨u,g⟩,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

end Belt

theorem Belt.shoreRows_secured {C : Belt} {κ : ℚ} {credit : Values} {qs : List Prism.Profile} {a b : ℚ} {ss : List RunRow} (h : C.shoreRows κ credit qs a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,b',ps,hv,hx⟩ := C.shore_hit κ credit qs h hd
  rw [Belt.shoreRow_eq] at hv
  refine Range.shore_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
