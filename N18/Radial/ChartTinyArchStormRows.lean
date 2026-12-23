import N18.Radial.ChartTinyArchStormGuard
import N18.Radial.ChartFirstInlandMastProof
import N18.Radial.ChartFirstInlandQuayProof
import N18.Radial.ChartTinyArchFineRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck

set_option maxRecDepth 6000
set_option maxHeartbeats 950000

def stormTested (d : Desk) (ts : List Parcel) (p : Arch.Directed.Pair) (zs : List Clip) :=
  ts.all (StormProof.guard d.nodes d.rates d.frame p (Lee.cap d zs))

theorem storm_stock_eq (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) :
    Cloud.stock (Storm.rows d p (Fjord.board d.frame ts)) = stock d p ts := by
  simp only [Cloud.stock,Storm.rows,stock,Fjord.board,List.flatMap_map]
  exact congrArg (fun f => List.map f _) (funext Outline.pack_eq)

theorem storm_tested_eq (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) (zs : List Clip) :
    Cloud.tested d (Storm.rows d p (Fjord.board d.frame ts)) zs = stormTested d ts p zs := by
  simp only [Cloud.tested,Storm.rows,Fjord.board,List.all_map,Function.comp_def,
    stormTested]
  rfl

def stormBill (x : Wind) (f : Range) (ts : List Parcel) :=
  dominant (Shade.prepared x.raw (finePanels x.desk.nodes x.desk.frame (lowerHalf f).baseFrame ts))
    (Shade.prepared x.raw (finePanels x.desk.nodes x.desk.frame (upperHalf f).baseFrame ts))

def stormCheck (box : Range) (ν : ℕ) (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Storm.board x.raw d.kernel).read
  let p := (stormBill x box ts).funded (contract H a)
  let bs := stock d p ts
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    stormTested d ts p (Incremental.retainedClips d j bs) && Upfront.fastValid H d.t a
      ((Quick.Incremental.retainedClips {d with kernel := H} (ν*j) (Quick.Incremental.retainedClips d j bs)).map Quick.Clip.decode) n z b ss

def stormSlow (box : Range) (ν : ℕ) (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Storm.board x.raw d.kernel).read
  let p := (stormBill x box ts).funded (contract H a)
  let bs := stock d p ts
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    stormTested d ts p (Quick.retainedClips d j bs) && Upfront.valid H d.t a ((Quick.retainedClips {d with kernel := H} (ν*j) (Quick.retainedClips d j bs)).map Quick.Clip.decode) n z b ss

theorem stormCheck_eq (box : Range) (ν : ℕ) (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    stormCheck box ν x a j n z b ss = stormSlow box ν x a j n z b ss := by
  simp only [stormCheck,stormSlow,
    Incremental.retainedClips_eq,
    Upfront.fastValid,Upfront.valid,sail_trim,sail_steps,center_ready]

end Floe
end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck Downwind

set_option maxRecDepth 6000
set_option maxHeartbeats 950000

theorem storm_ok {box : Range} {ν : ℕ} {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W : Cells} {n m : ℕ} {z credit beta : Values} {ss : List Rank.Segment}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T)
    (hxL : (lowerHalf box).baseFrame.c = g.c) (hxR : (upperHalf box).baseFrame.c = g.c)
    (split : Setup (lowerHalf box).baseFrame Q.T ∨ Setup (upperHalf box).baseFrame Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Orbit.averaged (Bank.both s ps) i j ≤ actual W i j)
    (hc : stormCheck box ν ⟨U,M,boardDesk W g r P⟩ credit n m z beta ss = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let p₀ := dominant (finePayAt U g (lowerHalf box).baseFrame P)
    (finePayAt U g (upperHalf box).baseFrame P)
  let H := (Storm.board U W).read
  let p := p₀.funded (contract H credit)
  let bs := Floe.retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  let zs := Quick.runPeel Pole.tariff W n (seed Wing.capacity) xs
  let ts := (corridors P).flatMap Corridor.parcels
  let cap := TinyNative.Delta.cost Pole.tariff W (fastStock (seed Wing.capacity) zs)
  rw [stormCheck_eq,stormSlow,precompute_eq] at hc
  change (decide (0 < basic g) && TinyNative.Cap.allowed Native.table M && TinyNative.Cap.allowed Native.table W &&
    TinyNative.Cap.allowed Native.table H && every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) &&
    p.check && xs.all Clip.ok && ts.all (StormProof.guard Native.table r g p cap) &&
    Upfront.valid H Pole.tariff credit ((Quick.runPeel Pole.tariff H (ν*n) (seed Wing.capacity) zs).map Clip.decode) m z beta ss) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c₀,f⟩,a⟩,f'⟩,h₀⟩,b⟩,c⟩,q⟩,e⟩ := hc
  obtain ⟨hs,hu,_⟩ := allowed_ok a
  obtain ⟨_,_,jb⟩ := allowed_ok f
  obtain ⟨rs,ru,_⟩ := allowed_ok f'
  obtain ⟨hv,hx,he⟩ := packed c
  have hf : Fits W (actual W) := fun _ _ => rfl
  have rf : Fits H (actual H) := fun _ _ => rfl
  have hm' : ∀ i j, StormProof.rule (Bank.both s ps) i j ≤ actual H i j :=
    StormProof.bound_price raw mix
  have rk (i j) := (StormProof.rule_nn hn i j).trans (hm' i j)
  obtain ⟨r₀,d⟩ := choose_ratio h (of_decide_eq_true c₀)
  let p' := (boost r₀ p₀).funded (contract H credit)
  intro A hA
  obtain ⟨a₁, ha₁, hd₁, hp₁⟩ := selectHalf (u := (lowerHalf box).baseFrame)
    (v := (upperHalf box).baseFrame) d hxL hxR split (fun a => finePayAt U g a P)
  have h' := Floe.fineDeduct ha₁ hd₁ ok raw full jb
    (fun _ _ => add_comm _ _) hn hp₁ hA
  have old := Downwind.transfer hn hs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Directed.funded_cross old ru rk rs rf hl
  have hd : Account r₀ p p' := account d.one ru rk rs rf hl
  have v : Covered (Arch.Directed.net Q p') (A \ Floe.omitted Q.T g r₀ P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact Floe.active_covered h d hd k ok b hv h'.meas (fun _ hy => hy.2)
  have kept := Fleet.sparse v hx hg hu hs hf (seed_ok hg) n
  have e' := Downwind.final_price kept (sound_peel hx W (seed Wing.capacity) n) hg hu hs hf
  have w := StormProof.windward h d hd k ok b hv h'.meas (fun _ hy => hy.2) q e'
  obtain ⟨B,sub,hB⟩ := StormProof.crop hm hn rs hm' h' w
  have hv' := Directed.funded_cross hB ru rk rs rf hl
  have bsok := sound_peel hx W (seed Wing.capacity) n
  have tight := Fleet.sparse (Downwind.restrict_cover kept sub) bsok hv' ru rs rf (seed_ok hv') (ν*n)
  exact Directed.funded_finish tight hl e hB ru rk rs rf
    (Arch.Directed.net_meas hm _)

end Floe
end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Range
open Cap.FastCheck

def storm (v : Range) (ν : ℕ) (credit : Values) (beta : Values) (ss : List Rank.Segment) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && Floe.stormCheck v ν (v.wind P) credit n m z beta ss


theorem storm_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)
    {ν : ℕ} {v : Range} {P : Route} {n m : ℕ} {z credit : Values} {beta : Values} {ss : List Rank.Segment} (h : v.storm ν credit beta ss P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Bridge.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.outer hp ht hq
  have hr : Bridge.t p ∈ Icc ((v.c₁/(7/100):ℚ):ℝ) ((v.c₂/(7/100):ℚ):ℝ) := by
    unfold bias at hc
    rw [Bridge.t]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Arch.Orbit.averaged (Bank.both (Bridge.t p) outerPairs) i j ≤ actual v.spinKernel i j :=
    Arch.Orbit.bound_ok outerPairs hr
  have hn := Bank.both_nn (Bridge.bounds hp hq) ((Bool.and_eq_true _ _).mp outer_check).1
  rw [wind_eq] at h
  have hf := Floe.storm_ok (Q := Q) (v.setup hc hb)
    (FineCheck.sameFirst v) (FineCheck.sameSecond v) (Floe.pick_half (T := Q.T) (v := v) hc hb)
    (v.prepared hp hq ht hi) ok
    hn ((Bridge.needed_covariant hp hq).meas _) (Directed.bound_ok outerPairs hr)
    (bound_ok outerPairs hr) upper h
  exact by_trim_outer hp hq ht (fun _ _ => add_comm _ _) (fun _ _ => le_rfl) hf he

end Range

namespace Belt
variable (C : Belt) (ν : ℕ) (credit : Values) (beta : Values) (segments : List Rank.Segment)

def stormRow (a : ℚ) (s : RunRow) :=
  usable s.path && Floe.stormCheck (C.slab a s.stop) ν (C.windAt a s) credit s.steps s.turns s.warm beta segments

theorem stormRow_eq (a : ℚ) (s : RunRow) :
    C.stormRow ν credit beta segments a s = (C.slab a s.stop).storm ν credit beta segments s.path s.steps s.turns s.warm := rfl

end Belt
end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Lightning
open Quick TinyNative.Delta.Directed Cloud

theorem rapid_eq (d : Desk) (p : Arch.Directed.Pair) (ts : List Sky.Tile) :
    Storm.rapid (PairedRates.prepare d.rates) d p ts = Storm.rows d p ts := by
  simp only [Storm.rapid,Gust.layers,Storm.rows,List.map_map,Function.comp_def,Mast.retain_eq]

def test (U : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Prism.Profile) :=
  let w := Ketch.steps U a ys n q.warm
  let js := Transit.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  let b := Prism.diagonal U w r q.base
  let M := Offset.candidate U w r b
  every (fun i => decide (0 < TinyNative.Delta.entry w i ∧ 0 < TinyNative.Delta.entry r i)) &&
    Quay.certify U v M w r (Reuse.tables js f w M.D a) q.pieces

theorem test_eq : test = Prism.test := by
  funext U v a ys n q
  simp only [test,Prism.test,Ketch.steps_eq,Transit.arrange_eq,Quay.certify_eq]

def check (box : Range) (ν : Nat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let bs := Ketch.board d
  let U := (Storm.board x.raw d.kernel).read
  let p := (Floe.atBest x box bs).funded (contract U a)
  let rs := Storm.rapid (PairedRates.prepare d.rates) d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Passage.retainedClips d j vs
  let zz := Passage.retainedClips {d with kernel := U} (ν*j) zs
  let ys := Sail.trim y (zz.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (test U d.t a ys n)

end Lightning

namespace StormCheck
open Quick

def chosen (box : Range) (ν : ℕ) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (q : Prism.Profile) :=
  let d := x.desk
  let H := (Storm.board x.raw d.kernel).read
  let ts := Quick.precompute d
  let p := (Floe.stormBill x box ts).funded (contract H a)
  let vs := Floe.stock d p ts
  let y := Upfront.late (contract H a)
  let zz := Quick.retainedClips {d with kernel := H} (ν*j) (Quick.retainedClips d j vs)
  let ys := Sail.trim y (zz.map Clip.decode)
  let w := Sail.steps H a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  Prism.diagonal H w r q.base

theorem check_sound {box : Range} {ν : ℕ} {x : TinyNative.Delta.Directed.Wind} {a : Values} {j n : ℕ}
    {qs : List Prism.Profile} (h : Lightning.check box ν x a j n qs = true) :
    ∃ q : Prism.Profile, ∃ b, Floe.stormCheck box ν x a j n q.warm b q.pieces = true := by
  simp only [Lightning.check,Lightning.test_eq,Ketch.board_eq,Lightning.rapid_eq,Floe.atBest_eq,Floe.storm_stock_eq,Floe.storm_tested_eq,
    Passage.retainedClips_eq,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨⟨h,r⟩,q,_,e⟩ := h
  refine ⟨q,chosen box ν x a j n q,?_⟩
  simp only [Floe.stormCheck,Upfront.fastValid,Midpoint.Fast.ready,Bool.and_eq_true,chosen,Floe.stormBill,
    Incremental.retainedClips_eq]
  simp only [Prism.test,Bool.and_eq_true] at e
  exact ⟨h,r,e⟩

end StormCheck

namespace Belt
variable (C : Belt) (ν : ℕ) (credit : Values) (qs : List Prism.Profile)

def stormChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Lightning.check (C.slab a s.stop) ν y credit s.steps s.turns qs) && stormChecks b x s.stop ss

def stormRows (a b : ℚ) (ss : List RunRow) := C.stormChecks ν credit qs b C.surfProto a ss

theorem storm_hit {a b : ℚ} {ss : List RunRow} (h : C.stormRows ν credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s b ps, C.stormRow ν credit b ps t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    rw [stormRows,surfProto_eq] at h
    change ((usable s.path && Lightning.check (C.slab a s.stop) ν (C.windAt a s) credit s.steps s.turns qs) && C.stormChecks ν credit qs b C.vaneProto s.stop ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · obtain ⟨u,d⟩ := (Bool.and_eq_true ..).mp v
      obtain ⟨q,b,g⟩ := StormCheck.check_sound d
      exact ⟨a,{ s with warm := q.warm },b,q.pieces,(Bool.and_eq_true ..).mpr ⟨u,g⟩,hx.1.le,e⟩
    refine ih (a := s.stop) ?_ ⟨e,hx.2⟩
    rwa [stormRows,surfProto_eq]

end Belt

theorem Belt.stormRows_secured {C : Belt} {ν : ℕ} {credit : Values} {qs : List Prism.Profile} {a b : ℚ} {ss : List RunRow} (h : C.stormRows ν credit qs a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,b',ps,hv,hx⟩ := C.storm_hit ν credit qs h hd
  rw [Belt.stormRow_eq] at hv
  refine Range.storm_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]
end Arch

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
