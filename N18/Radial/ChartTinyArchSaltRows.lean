import N18.Radial.ChartTinyArchSaltRange

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Shallows
open Quick TinyNative.Delta.Directed Cloud

def check (ν : Nat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := Surf.precompute d
  let bs := Fjord.board d.frame ts
  let U := (Salt.board x.raw d.kernel).read
  let p := (Fjord.front x bs).funded (contract U a)
  let rs := Salt.rows d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Mark.retainedClips d j vs
  let zz := Mark.retainedClips {d with kernel := U} (ν*j) zs
  let ys := Sail.trim y (zz.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Shallows

namespace SaltCheck
open Quick

def chosen (ν : ℕ) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (q : Prism.Profile) :=
  let d := x.desk
  let H := (Salt.board x.raw d.kernel).read
  let ts := Quick.precompute d
  let p := (Shade.prepared x.raw (Floe.panels d.nodes d.frame ts)).funded (contract H a)
  let vs := Floe.stock d p ts
  let y := Upfront.late (contract H a)
  let zz := Quick.retainedClips {d with kernel := H} (ν*j) (Quick.retainedClips d j vs)
  let ys := Sail.trim y (zz.map Clip.decode)
  let w := Sail.steps H a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  Prism.diagonal H w r q.base

theorem check_sound {ν : ℕ} {x : TinyNative.Delta.Directed.Wind} {a : Values} {j n : ℕ}
    {qs : List Prism.Profile} (h : Shallows.check ν x a j n qs = true) :
    ∃ q : Prism.Profile, ∃ b, Floe.saltCheck ν x a j n q.warm b q.pieces = true := by
  simp only [Shallows.check,Surf.precompute,funext Fleet.surf_strip_eq,Floe.front_eq,Floe.salt_stock_eq,Floe.salt_tested_eq,
    Mark.retainedClips_eq,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨⟨h,r⟩,q,_,e⟩ := h
  refine ⟨q,chosen ν x a j n q,?_⟩
  simp only [Floe.saltCheck,Upfront.fastValid,Midpoint.Fast.ready,Bool.and_eq_true,chosen,
    Incremental.retainedClips_eq]
  simp only [Prism.test,Bool.and_eq_true] at e
  exact ⟨h,r,e⟩

end SaltCheck

namespace Belt
variable (C : Belt) (ν : ℕ) (credit : Values) (qs : List Prism.Profile)

def saltChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Shallows.check ν y credit s.steps s.turns qs) && saltChecks b x s.stop ss

def saltRows (a b : ℚ) (ss : List RunRow) := C.saltChecks ν credit qs b C.surfProto a ss

theorem salt_hit {a b : ℚ} {ss : List RunRow} (h : C.saltRows ν credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s b ps, C.saltRow ν credit b ps t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    rw [saltRows,surfProto_eq] at h
    change ((usable s.path && Shallows.check ν (C.windAt a s) credit s.steps s.turns qs) && C.saltChecks ν credit qs b C.vaneProto s.stop ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · obtain ⟨u,d⟩ := (Bool.and_eq_true ..).mp v
      obtain ⟨q,b,g⟩ := SaltCheck.check_sound d
      exact ⟨a,{ s with warm := q.warm },b,q.pieces,(Bool.and_eq_true ..).mpr ⟨u,g⟩,hx.1.le,e⟩
    refine ih (a := s.stop) ?_ ⟨e,hx.2⟩
    rwa [saltRows,surfProto_eq]

end Belt

theorem Belt.saltRows_secured {C : Belt} {ν : ℕ} {credit : Values} {qs : List Prism.Profile} {a b : ℚ} {ss : List RunRow} (h : C.saltRows ν credit qs a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,b',ps,hv,hx⟩ := C.salt_hit ν credit qs h hd
  rw [Belt.saltRow_eq] at hv
  refine Range.salt_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
