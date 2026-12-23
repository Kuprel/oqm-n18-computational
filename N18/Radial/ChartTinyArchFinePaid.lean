import N18.Radial.ChartTinyArchFineCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe


open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck Downwind SprayCheck
open First.Inland.Tack (single single_sound)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

theorem fine_ok {v : SprayCheck.Plan} {Q : Scenario} {box : Range} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W : Cells} {n m : ℕ} {credit : Values} {qs : List Prism.Profile}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T)
    (hxL : (lowerHalf box).baseFrame.c = g.c) (hxR : (upperHalf box).baseFrame.c = g.c)
    (split : Setup (lowerHalf box).baseFrame Q.T ∨ Setup (upperHalf box).baseFrame Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Orbit.averaged (Bank.both s ps) i j ≤ actual W i j)
    (hc : FineCheck.check v box ⟨U,M,boardDesk W g r P⟩ credit n m qs = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let p₀ := dominant (finePayAt U g (lowerHalf box).baseFrame P)
    (finePayAt U g (upperHalf box).baseFrame P)
  let Y := (Shore.board v.start Native.table U W).read
  let H := (Shore.board v.stop Native.table U W).read
  let p := p₀.funded (contract H credit)
  let bs := Floe.retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  let zs := Quick.runPeel Pole.tariff W n (seed Wing.capacity) xs
  let ts := (corridors P).flatMap Corridor.parcels
  let cap := TinyNative.Delta.cost Pole.tariff W (fastStock (seed Wing.capacity) zs)
  let zz := Quick.runPeel Pole.tariff Y v.turns (seed Wing.capacity) zs
  let w₂ := TinyNative.Delta.cost Pole.tariff Y (fastStock (seed Wing.capacity) zz)
  let es := Quick.runPeel Pole.tariff H v.finish (seed Wing.capacity) zz
  let ys := (es.map Clip.decode).map (Reserve.adjust (Upfront.late (contract H credit)))
  rw [FineCheck.check_eq,FineCheck.slow,precompute_eq] at hc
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
    (v := (upperHalf box).baseFrame) d hxL hxR split (fun a => finePayAt U g a P)
  have h' := Floe.fineDeduct ha₁ hd₁ ok raw full jb
    (fun _ _ => add_comm _ _) hn hp₁ hA
  have old := Downwind.transfer hn hs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Directed.funded_cross old ru rk rs rf hl
  have hd : Account r₀ p p' := account d.one ru rk rs rf hl
  have cle : Covered (Arch.Directed.net Q p') (A \ Floe.omitted Q.T g r₀ P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact Floe.active_covered h d hd k ok b hv h'.meas (fun _ hy => hy.2)
  have kept := Fleet.sparse cle hx hg hu hs hf (seed_ok hg) n
  have e' := Downwind.final_price kept (sound_peel hx W (seed Wing.capacity) n) hg hu hs hf
  have w := Floe.windward h d hd k ok b hv h'.meas (fun _ hy => hy.2) q e'
  obtain ⟨B,sub,ob,hB⟩ := ShoreBound.renew hn tsym ht' h' w
  have hv' := Directed.funded_cross hB ru rk rs rf hl
  have bsok := sound_peel hx W (seed Wing.capacity) n
  have mid := Fleet.sparse (Downwind.restrict_cover kept sub) bsok hv' tu tsym tf (seed_ok hv') v.turns
  have snd := sound_peel bsok Y (seed Wing.capacity) v.turns
  have e'' := Downwind.final_price mid snd hv' tu tsym tf
  have w' := Floe.windward h d hd k ok b hv ob.meas (fun _ hy => (sub hy).2) q' e''
  obtain ⟨D,sub',hD⟩ := ShoreBound.crop hm hn rs hm' ob w'
  have hv'' := Directed.funded_cross hD ru rk rs rf hl
  have tight := Fleet.sparse (Downwind.restrict_cover mid sub') snd hv'' ru rs rf (seed_ok hv'') v.finish
  rcases result with ⟨w,pin⟩|⟨β,ss,pin⟩
  · exact Arch.Directed.pledged (w:=z) (p:=w) tight hl
      ⟨e,pin⟩ hD ru rk rs rf ru rs rf (fun _ _ => le_rfl) (Arch.Directed.net_meas hm _)
  exact Arch.Directed.pledged_rank (w:=z) (b:=β) (ss:=ss) tight hl
    ⟨e,pin⟩ hD ru rk rs rf ru rs rf (fun _ _ => le_rfl) (Arch.Directed.net_meas hm _)

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
