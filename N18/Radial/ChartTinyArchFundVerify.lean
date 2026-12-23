import N18.Radial.ChartTinyArchFundFinish

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Light
open Arch.Glow

open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck

def fundCheck (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let p := (Glint.prepay x ts).funded (contract d.kernel a)
  let bs := Lumen.stock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Upfront.fastValid d.kernel d.t a
      ((Quick.Incremental.retainedClips d j bs).map Quick.Clip.decode) n z b ss

def fundSlow (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let u := Quick.chargeFor { d with kernel := x.full } ts
  let ps := Glint.panels d.nodes d.frame ts
  let p := (Arch.Directed.prepare x.raw u ps).funded (contract d.kernel a)
  let bs := slowStock d p ts
  TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    Upfront.valid d.kernel d.t a ((Quick.retainedClips d j bs).map Quick.Clip.decode) n z b ss

theorem fundCheck_eq (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    fundCheck x a j n z b ss = fundSlow x a j n z b ss := by
  simp only [fundCheck,fundSlow,Glint.prepay,Current.prepare_eq,stock_eq,
    Arch.Directed.prepare,Fees.chargeFor_eq,Incremental.retainedClips_eq,
    Upfront.fastValid,Upfront.valid,sail_trim,sail_steps,center_ready]

theorem funded_ok {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W : Cells} {n m : ℕ} {z credit beta : Values} {ss : List Rank.Segment}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Orbit.averaged (Bank.both s ps) i j ≤ actual W i j)
    (hc : fundCheck ⟨U,M,boardDesk W g r P⟩ credit n m z beta ss = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let p₀ := initialPay U M g P
  let p := p₀.funded (contract W credit)
  let bs := Lumen.retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  rw [fundCheck_eq,fundSlow,precompute_eq] at hc
  change (TinyNative.Cap.allowed Native.table M && TinyNative.Cap.allowed Native.table W &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) && p.check &&
    xs.all Clip.ok && Upfront.valid W Pole.tariff credit ((Quick.runPeel Pole.tariff W n
      (seed Wing.capacity) xs).map Clip.decode) m z beta ss) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨f,a⟩,h₀⟩,b⟩,c⟩,e⟩ := hc
  obtain ⟨hs,hu,_⟩ := allowed_ok a
  obtain ⟨js,ju,jb⟩ := allowed_ok f
  obtain ⟨hv,hx,he⟩ := packed c
  have hf : Fits W (actual W) := fun _ _ => rfl
  have jf : Fits M (actual M) := fun _ _ => rfl
  have hk (i j) := (Orbit.averaged_nn hn i j).trans (mix i j)
  intro A hA
  have h' := deduct h ok raw full ju js (fun i j => (hn i j).trans (full i j)) jb jf
    (fun _ _ => add_comm _ _) hn hA
  obtain ⟨B,sub,hB⟩ := Arch.Directed.after hm hn hs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Directed.funded_weaker hB hu hk hs hf hl
  have v : Covered (Arch.Directed.net Q p) B (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact active_covered h k ok b hv hB.meas (fun _ hy => (sub hy).2)
  exact Directed.funded_finish (Fleet.sparse v hx hg hu hs hf (seed_ok hg) n) hl e hB hu hk hs hf
    (Arch.Directed.net_meas hm _)


end Light
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
