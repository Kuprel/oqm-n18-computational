import N18.Radial.ChartTinyArchTideVerify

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

open Ribbon (Fan tiles unit rejected deduct)
open Floe
open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck Downwind SprayCheck
open First.Inland.Tack (single single_sound)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

theorem conclude {fan : Fan} {v : SprayCheck.Plan} {Q : Scenario} {box : Range} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W L R T : Cells} {n m : ℕ} {credit : Values} {qs : List Prism.Profile}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T)
    (hxL : (lowerHalf box).baseFrame.c = g.c) (hxR : (upperHalf box).baseFrame.c = g.c)
    (split : Setup (lowerHalf box).baseFrame Q.T ∨ Setup (upperHalf box).baseFrame Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Orbit.averaged (Bank.both s ps) i j ≤ actual W i j)
    (point : T = L ∨ T = R)
    (rawT : ∀ i j, Bank.both s ps i j ≤ actual T i j)
    (hc : Tide.check fan v box ⟨U,M,boardDesk W g r P⟩ L R credit n m qs = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let unitCost (J : Cells) := dominant (unit fan J g (lowerHalf box).baseFrame P)
    (unit fan J g (upperHalf box).baseFrame P)
  let p₀ := dominant (unitCost L) (unitCost R)
  let Y := (Shore.board v.start Native.table U W).read
  let H := (Shore.board v.stop Native.table U W).read
  let p := p₀.funded (contract H credit)
  let bs := ((corridors P).flatMap (tiles fan)).flatMap (Rise.retainAt Native.table r g p)
  let xs := bs.map Quick.pack
  let zs := Quick.runPeel Pole.tariff W n (seed Wing.capacity) xs
  let ts := (corridors P).flatMap (tiles fan)
  let cap := TinyNative.Delta.cost Pole.tariff W (fastStock (seed Wing.capacity) zs)
  let zz := Quick.runPeel Pole.tariff Y v.turns (seed Wing.capacity) zs
  let w₂ := TinyNative.Delta.cost Pole.tariff Y (fastStock (seed Wing.capacity) zz)
  let es := Quick.runPeel Pole.tariff H v.finish (seed Wing.capacity) zz
  let ys := (es.map Clip.decode).map (Reserve.adjust (Upfront.late (contract H credit)))
  rw [Tide.check_eq,Tide.slow] at hc
  change (decide (0 < basic g) && TinyNative.Cap.allowed Native.table M && TinyNative.Cap.allowed Native.table W &&
    TinyNative.Cap.allowed Native.table Y && TinyNative.Cap.allowed Native.table H && every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) &&
    p.check && xs.all Clip.ok && ts.all (Rise.guard v.start Native.table r g p cap) &&
    ts.all (Rise.guard v.stop Native.table r g p w₂) &&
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
  let p' := (boost r₀ p₀).funded (contract H (amplify r₀ credit))
  intro A hA
  obtain ⟨a₁, ha₁, hd₁, hp₁⟩ := selectHalf (u := (lowerHalf box).baseFrame)
    (v := (upperHalf box).baseFrame) d hxL hxR split (fun a => unit fan T g a P)
  have paid : ∀ i, person (unit fan T g a₁ P) i ≤ person p₀ i := by
    intro i
    refine (hp₁ i).trans ?_
    change person (unitCost T) i ≤ person (dominant (unitCost L) (unitCost R)) i
    rcases point with h|h
    · rw [h]
      exact domL _ _ _
    rw [h]
    exact domR _ _ _
  have h' := deduct (fan := fan) ha₁ hd₁ ok rawT full jb
    (fun _ _ => add_comm _ _) hn paid hA
  have old := Downwind.transfer hn hs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hlo := Rise.amplify_nonneg d.pos hl
  have hg := Directed.funded_cross old ru rk rs rf hlo
  have hd : Account r₀ p p' := Rise.account r₀ H credit p₀
  have cle : Rise.Seen r₀ (Arch.Directed.net Q p') (A \ rejected fan Q.T g r₀ P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact Rise.cover (fan := fan) h d hd k ok b hv h'.meas (fun _ hy => hy.2)
  have kept := Rise.sparse d.one cle hx hg hu hs hf (Rise.seed_ok d.one hg) n
  have e' := Rise.final_price d.one kept (sound_peel hx W (seed Wing.capacity) n) hg hu hs hf
  have w := Rise.shelter (fan := fan) h d hd k ok b hv h'.meas (fun _ hy => hy.2) q e'
  obtain ⟨B,sub,ob,hB⟩ := ShoreBound.renew hn tsym ht' h' w
  have hv' := Directed.funded_cross hB ru rk rs rf hlo
  have bsok := sound_peel hx W (seed Wing.capacity) n
  have mid := Rise.sparse d.one (Downwind.restrict_cover kept sub) bsok hv' tu tsym tf (Rise.seed_ok d.one hv') v.turns
  have snd := sound_peel bsok Y (seed Wing.capacity) v.turns
  have e'' := Rise.final_price d.one mid snd hv' tu tsym tf
  have w' := Rise.shelter (fan := fan) h d hd k ok b hv ob.meas (fun _ hy => (sub hy).2) q' e''
  obtain ⟨D,sub',hD⟩ := ShoreBound.crop hm hn rs hm' ob w'
  have hv'' := Directed.funded_cross hD ru rk rs rf hlo
  have tight := Rise.sparse d.one (Downwind.restrict_cover mid sub') snd hv'' ru rs rf (Rise.seed_ok d.one hv'') v.finish
  exact Rise.finish d.one tight hl e ⟨z,result⟩ hD ru rk rs rf (Arch.Directed.net_meas hm _)

end Tide

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
