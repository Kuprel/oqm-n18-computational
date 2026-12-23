import N18.Radial.ChartTinyArchSurgeRange

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Surge
open Quick TinyNative.Delta.Directed Cloud

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := Surf.precompute d
  let bs := Fjord.board d.frame ts
  let U := (Shore.board s d.nodes x.raw d.kernel).read
  let p := (Fjord.front x bs).funded (contract U a)
  let rs := Fjord.rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Mark.retainedClips d j vs
  let zz := Mark.retainedClips {d with kernel := U} j zs
  let ys := Sail.trim y (zz.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Surge

namespace SurgeCheck
open Quick

def chosen (κ : ℚ) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (q : Prism.Profile) :=
  let d := x.desk
  let H := (Shore.board κ d.nodes x.raw d.kernel).read
  let ts := Quick.precompute d
  let p := (Shade.prepared x.raw (Floe.panels d.nodes d.frame ts)).funded (contract H a)
  let vs := Floe.stock d p ts
  let y := Upfront.late (contract H a)
  let zz := Quick.retainedClips {d with kernel := H} j (Quick.retainedClips d j vs)
  let ys := Sail.trim y (zz.map Clip.decode)
  let w := Sail.steps H a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  Prism.diagonal H w r q.base

theorem check_sound {κ : ℚ} {x : TinyNative.Delta.Directed.Wind} {a : Values} {j n : ℕ}
    {qs : List Prism.Profile} (h : Surge.check κ x a j n qs = true) :
    ∃ q : Prism.Profile, ∃ b, Floe.surgeCheck κ x a j n q.warm b q.pieces = true := by
  simp only [Surge.check,Surf.precompute,funext Fleet.surf_strip_eq,Floe.front_eq,Floe.stock_eq,Floe.tested_eq,
    Mark.retainedClips_eq,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨⟨h,r⟩,q,_,e⟩ := h
  refine ⟨q,chosen κ x a j n q,?_⟩
  simp only [Floe.surgeCheck,Upfront.fastValid,Midpoint.Fast.ready,Bool.and_eq_true,chosen,
    Incremental.retainedClips_eq]
  simp only [Prism.test,Bool.and_eq_true] at e
  exact ⟨h,r,e⟩

end SurgeCheck

namespace Belt
variable (C : Belt) (κ : ℚ) (credit : Values) (qs : List Prism.Profile)

def surgeChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Surge.check κ y credit s.steps s.turns qs) && surgeChecks b x s.stop ss

def surgeRows (a b : ℚ) (ss : List RunRow) := C.surgeChecks κ credit qs b C.surfProto a ss

theorem surge_hit {a b : ℚ} {ss : List RunRow} (h : C.surgeRows κ credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s b ps, C.surgeRow κ credit b ps t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    rw [surgeRows,surfProto_eq] at h
    change ((usable s.path && Surge.check κ (C.windAt a s) credit s.steps s.turns qs) && C.surgeChecks κ credit qs b C.vaneProto s.stop ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · obtain ⟨u,d⟩ := (Bool.and_eq_true ..).mp v
      obtain ⟨q,b,g⟩ := SurgeCheck.check_sound d
      exact ⟨a,{ s with warm := q.warm },b,q.pieces,(Bool.and_eq_true ..).mpr ⟨u,g⟩,hx.1.le,e⟩
    refine ih (a := s.stop) ?_ ⟨e,hx.2⟩
    rwa [surgeRows,surfProto_eq]

end Belt

theorem Belt.surgeRows_secured {C : Belt} {κ : ℚ} {credit : Values} {qs : List Prism.Profile} {a b : ℚ} {ss : List RunRow} (h : C.surgeRows κ credit qs a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,b',ps,hv,hx⟩ := C.surge_hit κ credit qs h hd
  rw [Belt.surgeRow_eq] at hv
  refine Range.surge_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
