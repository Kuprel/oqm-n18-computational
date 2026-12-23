import N18.Radial.ChartFirstInlandTackCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Tack
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Tiny.Arch.Light Tiny.Arch.ShadePay Tiny.Arch.Directed Fleet

theorem verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W V L R : Cells} {n m : ℕ} {credit : Values} {qs : List Choice}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Tiny.Arch.Orbit.averaged (Bank.both s ps) i j ≤ actual V i j)
    (hv : V = L ∨ V = R) (leK : ∀ i j, actual V i j ≤ actual W i j)
    (hc : check ⟨U,M,boardDesk W g r P⟩ L R credit n m qs = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let p₀ := Floe.initialPay U g P
  let p := p₀.funded (contract W credit)
  let bs := Floe.retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  let zs := Quick.runPeel Pole.tariff W n (seed Wing.capacity) xs
  let es := (zs.map Clip.decode).map (Reserve.adjust (Upfront.late (contract W credit)))
  rw [check_eq,slow,precompute_eq] at hc
  change (decide (0 < basic g) && TinyNative.Cap.allowed Native.table M &&
    TinyNative.Cap.allowed Native.table W && TinyNative.Cap.allowed Native.table L &&
    TinyNative.Cap.allowed Native.table R &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) &&
    p.check && xs.all Clip.ok && checkBlocks es && qs.any (select W L R Tiny.Pole.tariff credit es m)) = true at hc
  simp only [Bool.and_eq_true,List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c₀,f⟩,a⟩,left⟩,right⟩,h₀⟩,b⟩,c⟩,e⟩,q,_,passes⟩ := hc
  obtain ⟨w,result⟩ := select_sound hv passes
  have pin₀ : TinyNative.Cap.allowed Native.table V = true := by
    rcases hv with rfl|rfl
    · exact left
    exact right
  obtain ⟨vs,vu,_⟩ := allowed_ok pin₀
  obtain ⟨hs,hu,_⟩ := allowed_ok a
  obtain ⟨_,_,jb⟩ := allowed_ok f
  obtain ⟨vv,hx,he⟩ := packed c
  have hf : Tiny.Pole.Fits W (actual W) := fun _ _ => rfl
  have vf : Tiny.Pole.Fits V (actual V) := fun _ _ => rfl
  have vn (i j) := (Tiny.Arch.Orbit.averaged_nn hn i j).trans (mix i j)
  have mn (i j) := (vn i j).trans (leK i j)
  obtain ⟨r₀,d⟩ := Floe.choose_ratio h (of_decide_eq_true c₀)
  let p' := (Floe.boost r₀ p₀).funded (contract W credit)
  intro A hA
  have h' := Floe.deduct h d ok raw full jb
    (fun _ _ => add_comm _ _) hn hA
  have old := Downwind.transfer hn vs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Tiny.Arch.Directed.funded_cross (Endpoint.enlarge leK old) hu mn hs hf hl
  have hd : Floe.Account r₀ p p' := Floe.account d.one hu mn hs hf hl
  have v : Covered (Tiny.Arch.Directed.net Q p') (A \ Floe.omitted Q.T g r₀ P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact Floe.active_covered h d hd k ok b vv h'.meas (fun _ hy => hy.2)
  have kept := Fleet.sparse v hx hg hu hs hf (seed_ok hg) n
  rcases result with ⟨p,pin⟩|⟨b,ss,pin⟩
  · exact Tiny.Arch.Directed.pledged (w:=w) (p:=p) kept hl
      ⟨e,pin⟩ old vu vn vs vf hu hs hf leK (net_meas hm _)
  exact Tiny.Arch.Directed.pledged_rank (w:=w) (b:=b) (ss:=ss) kept hl
    ⟨e,pin⟩ old vu vn vs vf hu hs hf leK (net_meas hm _)

end Chart.First.Inland.Tack
end
end N18.Interpolation.LabelLaw.Ball
