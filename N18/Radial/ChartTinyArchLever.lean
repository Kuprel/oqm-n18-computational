import N18.Radial.ChartTinyArchCurrentRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Lever
open TinyNative.Delta.Directed Quick

/-- Pick the diagonal separately for each inclination subinterval. -/
def check (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (z : Values)
    (bs : List Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let p := (Current.prepay x ts).active (contract d.kernel a)
  let vs := Breeze.stock d p ts
  let y := Split.late (contract d.kernel a)
  let ys := Sail.trim y ((Incremental.retainedClips d j vs).map Clip.decode)
  let w := Sail.steps d.kernel a ys n z
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  TinyNative.Cap.allowed d.nodes x.full && d.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && vs.all Quick.Clip.ok && checkBlocks ys &&
    every (fun i => decide (0 < TinyNative.Delta.entry w i ∧ 0 < TinyNative.Delta.entry r i)) &&
    bs.any fun b =>
      let M := Offset.candidate d.kernel w r b
      Midpoint.Fast.certify d.kernel d.t M w r (Reuse.tables js f w M.D a) ss

theorem check_sound {x : TinyNative.Delta.Directed.Wind} {a : Values} {j n : ℕ} {z : Values}
    {bs : List Values} {ss : List Rank.Segment} (h : check x a j n z bs ss = true) :
    ∃ b, TinyNative.Delta.Directed.check x a j n z b ss = true := by
  simp only [check,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨⟨⟨h,r⟩,u⟩,b,_,e⟩ := h
  refine ⟨b,?_⟩
  rw [← Current.check_eq]
  simp only [Current.check,Midpoint.Fast.valid,Midpoint.Fast.ready,Bool.and_eq_true]
  exact ⟨h,r,u,e⟩

end Lever

namespace Belt
variable (C : Belt) (credit : Values) (beta : List Values) (segments : List Rank.Segment)

def leverChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Lever.check y credit s.steps s.turns s.warm beta segments) && leverChecks b x s.stop ss

def leverRows (a b : ℚ) (ss : List RunRow) := C.leverChecks credit beta segments b C.vaneProto a ss

theorem lever_hit {a b : ℚ} {ss : List RunRow} (h : C.leverRows credit beta segments a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s b, C.vaneRow credit b segments t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change ((usable s.path && Lever.check (C.windAt a s) credit s.steps s.turns s.warm beta segments) && C.leverRows credit beta segments s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · obtain ⟨u,d⟩ := (Bool.and_eq_true ..).mp v
      obtain ⟨b,g⟩ := Lever.check_sound d
      exact ⟨a,s,b,(Bool.and_eq_true ..).mpr ⟨u,g⟩,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

end Belt

theorem Belt.leverRows_secured {C : Belt} {credit : Values} {beta : List Values} {segments : List Rank.Segment} {a b : ℚ} {ss : List RunRow} (h : C.leverRows credit beta segments a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,b',hv,hx⟩ := C.lever_hit credit beta segments h hd
  rw [Belt.vaneRow_eq] at hv
  refine Range.vane_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]



end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
