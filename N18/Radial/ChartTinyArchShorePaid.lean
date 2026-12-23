import N18.Radial.ChartTinyArchShoreVerify

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Berth
open Arch.Light
open Arch.ShadePay
open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck Downwind

theorem shore_ok {κ : ℚ} {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W : Cells} {n m : ℕ} {z credit beta : Values} {ss : List Rank.Segment}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Orbit.averaged (Bank.both s ps) i j ≤ actual W i j)
    (hc : shoreCheck κ ⟨U,M,boardDesk W g r P⟩ credit n m z beta ss = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let p₀ := initialPay U g P
  let H := (Shore.board κ Native.table U W).read
  let p := p₀.funded (contract H credit)
  let bs := Berth.retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  let zs := Quick.runPeel Pole.tariff W n (seed Wing.capacity) xs
  let ts := (corridors P).flatMap Corridor.parcels
  let cap := TinyNative.Delta.cost Pole.tariff W (fastStock (seed Wing.capacity) zs)
  rw [shoreCheck_eq,shoreSlow,precompute_eq] at hc
  change (TinyNative.Cap.allowed Native.table M && TinyNative.Cap.allowed Native.table W &&
    TinyNative.Cap.allowed Native.table H && every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) &&
    p.check && xs.all Clip.ok && ts.all (Berth.guard κ Native.table r g p cap) &&
    Upfront.valid H Pole.tariff credit (zs.map Clip.decode) m z beta ss) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨f,a⟩,f'⟩,h₀⟩,b⟩,c⟩,q⟩,e⟩ := hc
  obtain ⟨hs,hu,_⟩ := allowed_ok a
  obtain ⟨_,_,jb⟩ := allowed_ok f
  obtain ⟨rs,ru,_⟩ := allowed_ok f'
  obtain ⟨hv,hx,he⟩ := packed c
  have hf : Fits W (actual W) := fun _ _ => rfl
  have rf : Fits H (actual H) := fun _ _ => rfl
  have hm' : ∀ i j, ShoreBound.rule κ (Bank.both s ps) i j ≤ actual H i j :=
    ShoreBound.bound_price κ raw mix
  have rk (i j) := (ShoreBound.rule_nn (v := κ) hn i j).trans (hm' i j)
  intro A hA
  have h' := ShadePay.deduct h ok raw full jb
    (fun _ _ => add_comm _ _) hn hA
  have old := Downwind.transfer hn hs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Directed.funded_cross old ru rk rs rf hl
  have v : Covered (Arch.Directed.net Q p) (A \ omitted Q.T g P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact Berth.active_covered h k ok b hv h'.meas (fun _ hy => hy.2)
  have kept := Fleet.sparse v hx hg hu hs hf (seed_ok hg) n
  have e' := Downwind.final_price kept (sound_peel hx W (seed Wing.capacity) n) hg hu hs hf
  have w := Berth.windward h k ok b hv h'.meas (fun _ hy => hy.2) q e'
  obtain ⟨B,sub,hB⟩ := ShoreBound.crop hm hn rs hm' h' w
  exact Directed.funded_finish (Downwind.restrict_cover kept sub) hl e hB ru rk rs rf
    (Arch.Directed.net_meas hm _)

end Berth

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
