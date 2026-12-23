import N18.Radial.ChartTinyArchRibbonCover

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Ribbon
open Quick Fleet
open First.Inland.Tack (single)

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def check (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := d.lanes.flatMap (tiles fan)
  let cache := Fjord.board d.frame ts
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Floe.atBest x f cache).funded (contract U a)
  let layers := Spray.layers d p cache
  let rs := Spray.view v.start layers
  let bs := Cloud.stock rs
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := Spray.peel d j bs
  let zz := Spray.peel c v.turns zs
  let es := Spray.peel u v.finish zz
  let ys := Sail.trim (Upfront.late (contract U a)) (es.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Cloud.tested d rs zs &&
    Cloud.tested c (Spray.view v.stop layers) zz &&
    checkBlocks ys && qs.any (single U U d.t a ys n)

def slow (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := d.lanes.flatMap (tiles fan)
  let V := (Shore.board v.start d.nodes x.raw d.kernel).read
  let U := (Shore.board v.stop d.nodes x.raw d.kernel).read
  let p := (Floe.dominant (Shade.prepared x.raw (Floe.finePanels d.nodes d.frame (Floe.lowerHalf f).baseFrame ts))
    (Shade.prepared x.raw (Floe.finePanels d.nodes d.frame (Floe.upperHalf f).baseFrame ts))).funded (contract U a)
  let bs := Floe.stock d p ts
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := Quick.retainedClips d j bs
  let zz := Quick.retainedClips c v.turns zs
  let es := Quick.retainedClips u v.finish zz
  let ys := (es.map Clip.decode).map (Reserve.adjust (Upfront.late (contract U a)))
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Floe.tested v.start d ts p zs &&
    Floe.tested v.stop c ts p zz &&
    checkBlocks ys && qs.any (single U U d.t a ys n)


theorem check_eq (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    check fan v f x a j n qs = slow fan v f x a j n qs := by
  simp only [check,slow,Spray.aim,SprayCheck.view_eq,
    Floe.atBest_eq,Floe.stock_eq,Floe.tested_eq,SprayCheck.guard_eq,Spray.peel,Passage.retainedClips_eq,sail_trim]


def fast (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := board fan d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Floe.atBest x f cache).funded (contract U a)
  let layers := Gust.layers bundle d p cache
  let rs := Spray.view v.start layers
  let bs := Cloud.stock rs
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := Spray.peel d j bs
  let zz := Spray.peel c v.turns zs
  let es := Spray.peel u v.finish zz
  let ys := Sail.trim (Upfront.late (contract U a)) (es.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Cloud.tested d rs zs &&
    Cloud.tested c (Spray.view v.stop layers) zz &&
    checkBlocks ys && qs.any (GustCheck.single U U d.t a ys n)

theorem fast_eq (fan : Fan) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind)
    (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    fast fan (PairedRates.prepare x.desk.rates) v f x a j n qs = check fan v f x a j n qs := by
  simp only [fast,check,board_eq,
    GustCheck.layers_eq,GustCheck.single_func]

end Ribbon

namespace Ribbon
open Floe
open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck Downwind SprayCheck
open First.Inland.Tack (single single_sound)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

theorem conclude {fan : Fan} {v : SprayCheck.Plan} {Q : Scenario} {box : Range} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W : Cells} {n m : ℕ} {credit : Values} {qs : List Prism.Profile}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T)
    (hxL : (lowerHalf box).baseFrame.c = g.c) (hxR : (upperHalf box).baseFrame.c = g.c)
    (split : Setup (lowerHalf box).baseFrame Q.T ∨ Setup (upperHalf box).baseFrame Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Orbit.averaged (Bank.both s ps) i j ≤ actual W i j)
    (hc : check fan v box ⟨U,M,boardDesk W g r P⟩ credit n m qs = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let p₀ := dominant (unit fan U g (lowerHalf box).baseFrame P)
    (unit fan U g (upperHalf box).baseFrame P)
  let Y := (Shore.board v.start Native.table U W).read
  let H := (Shore.board v.stop Native.table U W).read
  let p := p₀.funded (contract H credit)
  let bs := ((corridors P).flatMap (tiles fan)).flatMap (Floe.retainAt Native.table r g p)
  let xs := bs.map Quick.pack
  let zs := Quick.runPeel Pole.tariff W n (seed Wing.capacity) xs
  let ts := (corridors P).flatMap (tiles fan)
  let cap := TinyNative.Delta.cost Pole.tariff W (fastStock (seed Wing.capacity) zs)
  let zz := Quick.runPeel Pole.tariff Y v.turns (seed Wing.capacity) zs
  let w₂ := TinyNative.Delta.cost Pole.tariff Y (fastStock (seed Wing.capacity) zz)
  let es := Quick.runPeel Pole.tariff H v.finish (seed Wing.capacity) zz
  let ys := (es.map Clip.decode).map (Reserve.adjust (Upfront.late (contract H credit)))
  rw [check_eq,slow] at hc
  change (decide (0 < basic g) && TinyNative.Cap.allowed Native.table M && TinyNative.Cap.allowed Native.table W &&
    TinyNative.Cap.allowed Native.table Y && TinyNative.Cap.allowed Native.table H && every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) &&
    p.check && xs.all Clip.ok && ts.all (Floe.guard v.start Native.table r g p cap) &&
    ts.all (Floe.guard v.stop Native.table r g p w₂) &&
    checkBlocks ys && qs.any (single H H Pole.tariff credit ys m)) = true at hc
  simp only [Bool.and_eq_true,List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c₀,f⟩,a⟩,a'⟩,f'⟩,h₀⟩,b⟩,c⟩,q⟩,q'⟩,e⟩,mode,_,sel⟩ := hc
  obtain ⟨z,result⟩ := single_sound sel
  obtain ⟨tsym,tu,_⟩ := allowed_ok a'
  have tf : Fits Y (actual Y) := fun _ _ => rfl
  have ht' := ShoreBound.bound_price v.start raw mix
  obtain ⟨hs,hu,_⟩ := allowed_ok a
  obtain ⟨_,_,jb⟩ := allowed_ok f
  obtain ⟨rs,ru,_⟩ := allowed_ok f'
  obtain ⟨hv,hx,he⟩ := packed c
  have hf : Fits W (actual W) := fun _ _ => rfl
  have rf : Fits H (actual H) := fun _ _ => rfl
  have hm' : ∀ i j, ShoreBound.rule v.stop (Bank.both s ps) i j ≤ actual H i j :=
    ShoreBound.bound_price v.stop raw mix
  have rk (i j) := (ShoreBound.rule_nn (v := v.stop) hn i j).trans (hm' i j)
  obtain ⟨r₀,d⟩ := choose_ratio h (of_decide_eq_true c₀)
  let p' := (boost r₀ p₀).funded (contract H credit)
  intro A hA
  obtain ⟨a₁, ha₁, hd₁, hp₁⟩ := selectHalf (u := (lowerHalf box).baseFrame)
    (v := (upperHalf box).baseFrame) d hxL hxR split (fun a => unit fan U g a P)
  have h' := deduct (fan := fan) ha₁ hd₁ ok raw full jb
    (fun _ _ => add_comm _ _) hn hp₁ hA
  have old := Downwind.transfer hn hs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Directed.funded_cross old ru rk rs rf hl
  have hd : Account r₀ p p' := account d.one ru rk rs rf hl
  have cle : Covered (Arch.Directed.net Q p') (A \ rejected fan Q.T g r₀ P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact cover (fan := fan) h d hd k ok b hv h'.meas (fun _ hy => hy.2)
  have kept := Fleet.sparse cle hx hg hu hs hf (seed_ok hg) n
  have e' := Downwind.final_price kept (sound_peel hx W (seed Wing.capacity) n) hg hu hs hf
  have w := shelter (fan := fan) h d hd k ok b hv h'.meas (fun _ hy => hy.2) q e'
  obtain ⟨B,sub,ob,hB⟩ := ShoreBound.renew hn tsym ht' h' w
  have hv' := Directed.funded_cross hB ru rk rs rf hl
  have bsok := sound_peel hx W (seed Wing.capacity) n
  have mid := Fleet.sparse (Downwind.restrict_cover kept sub) bsok hv' tu tsym tf (seed_ok hv') v.turns
  have snd := sound_peel bsok Y (seed Wing.capacity) v.turns
  have e'' := Downwind.final_price mid snd hv' tu tsym tf
  have w' := shelter (fan := fan) h d hd k ok b hv ob.meas (fun _ hy => (sub hy).2) q' e''
  obtain ⟨D,sub',hD⟩ := ShoreBound.crop hm hn rs hm' ob w'
  have hv'' := Directed.funded_cross hD ru rk rs rf hl
  have tight := Fleet.sparse (Downwind.restrict_cover mid sub') snd hv'' ru rs rf (seed_ok hv'') v.finish
  rcases result with ⟨w,pin⟩|⟨β,ss,pin⟩
  · exact Arch.Directed.pledged (w:=z) (p:=w) tight hl
      ⟨e,pin⟩ hD ru rk rs rf ru rs rf (fun _ _ => le_rfl) (Arch.Directed.net_meas hm _)
  exact Arch.Directed.pledged_rank (w:=z) (b:=β) (ss:=ss) tight hl
    ⟨e,pin⟩ hD ru rk rs rf ru rs rf (fun _ _ => le_rfl) (Arch.Directed.net_meas hm _)

end Ribbon

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
