import N18.Radial.ChartFirstInlandCrosswind

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Crosswind
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Tiny.Arch.Light Tiny.Arch.ShadePay Tiny.Arch.Directed Fleet

theorem verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W V L R : Cells} {n m : ℕ} {z credit : Values}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Tiny.Arch.Orbit.averaged (Bank.both s ps) i j ≤ actual V i j)
    (hv : V = L ∨ V = R) (leK : ∀ i j, actual V i j ≤ actual W i j)
    (hc : check ⟨U,M,boardDesk W g r P⟩ L R credit n m z = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let p₀ := ShadePay.initialPay U g P
  let p := p₀.funded (contract W credit)
  let bs := Berth.retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  let zs := Quick.runPeel Pole.tariff W n (seed Wing.capacity) xs
  let es := (zs.map Clip.decode).map (Reserve.adjust (Upfront.late (contract W credit)))
  rw [check_eq,slow,precompute_eq] at hc
  change (TinyNative.Cap.allowed Native.table M && TinyNative.Cap.allowed Native.table W &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) &&
    p.check && xs.all Clip.ok && checkBlocks es && choose W L R credit es m z) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨f,a⟩,h₀⟩,b⟩,c⟩,e⟩,q⟩ := hc
  obtain ⟨w,left,right⟩ := witness q
  let amounts := Reserve.charges credit es w
  have pin : Propel.pin V w amounts = true := by
    rcases hv with rfl|rfl
    · exact left
    exact right
  obtain ⟨pin₀,pin₁⟩ := (Bool.and_eq_true ..).mp pin
  obtain ⟨vs,vu,_⟩ := allowed_ok pin₀
  obtain ⟨hs,hu,_⟩ := allowed_ok a
  obtain ⟨_,_,jb⟩ := allowed_ok f
  obtain ⟨vv,hx,he⟩ := packed c
  have hf : Tiny.Pole.Fits W (actual W) := fun _ _ => rfl
  have vf : Tiny.Pole.Fits V (actual V) := fun _ _ => rfl
  have vn (i j) := (Tiny.Arch.Orbit.averaged_nn hn i j).trans (mix i j)
  have mn (i j) := (vn i j).trans (leK i j)
  intro A hA
  have h' := ShadePay.deduct h ok raw full jb
    (fun _ _ => add_comm _ _) hn hA
  have old := Downwind.transfer hn vs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Tiny.Arch.Directed.funded_cross (Endpoint.enlarge leK old) hu mn hs hf hl
  have v : Covered (Tiny.Arch.Directed.net Q p) (A \ omitted Q.T g P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact Berth.active_covered h k ok b vv h'.meas (fun _ hy => hy.2)
  have kept := Fleet.sparse v hx hg hu hs hf (seed_ok hg) n
  exact Tiny.Arch.Directed.pledged (w:=w) (p:=Propel.spin V w amounts) kept hl
    ⟨e,pin₁⟩ old vu vn vs vf hu hs hf leK (net_meas hm _)

end Chart.First.Inland.Crosswind
end
end N18.Interpolation.LabelLaw.Ball
