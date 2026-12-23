import N18.Radial.ChartFirstInlandTrussCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers

open Tiny.Arch
open Tiny.Pole N18.Radial.TinyNative.Delta

namespace Truss
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

open Ribbon (Fan tiles unit rejected deduct)
open Floe
open Tiny.Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck Downwind SprayCheck
open First.Inland.Tack (Choice select_sound)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

theorem conclude {fan : Fan} {Q : Scenario} {box : Tiny.Arch.Range} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W L R T A B V : Cells} {n m : ℕ} {credit : Values} {qs : List Choice}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T)
    (hxL : (lowerHalf box).baseFrame.c = g.c) (hxR : (upperHalf box).baseFrame.c = g.c)
    (split : Setup (lowerHalf box).baseFrame Q.T ∨ Setup (upperHalf box).baseFrame Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Tiny.Arch.Orbit.averaged (Bank.both s ps) i j ≤ actual V i j)
    (leW : ∀ i j, actual V i j ≤ actual W i j)
    (side : V = A ∨ V = B)
    (point : T = L ∨ T = R)
    (rawT : ∀ i j, Bank.both s ps i j ≤ actual T i j)
    (hc : Truss.check fan box ⟨U,M,boardDesk W g r P⟩ L R A B credit n m qs = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let unitCost (J : Cells) := dominant (unit fan J g (lowerHalf box).baseFrame P)
    (unit fan J g (upperHalf box).baseFrame P)
  let p₀ := dominant (unitCost L) (unitCost R)
  let p := p₀.funded (contract W credit)
  let bs := ((corridors P).flatMap (tiles fan)).flatMap (Rise.retainAt Native.table r g p)
  let xs := bs.map Quick.pack
  let zs := Quick.runPeel Tiny.Pole.tariff W n (seed Wing.capacity) xs
  let ys := (zs.map Clip.decode).map (Reserve.adjust (Upfront.late (contract W credit)))
  rw [Truss.check_eq,Truss.slow] at hc
  change (decide (0 < basic g) && TinyNative.Cap.allowed Native.table M && TinyNative.Cap.allowed Native.table W &&
    TinyNative.Cap.allowed Native.table A && TinyNative.Cap.allowed Native.table B &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) &&
    p.check && xs.all Clip.ok && checkBlocks ys && (Spire.options qs).any (Tack.select W A B Tiny.Pole.tariff credit ys m)) = true at hc
  simp only [Bool.and_eq_true,List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c₀,f⟩,a⟩,left⟩,right⟩,h₀⟩,b⟩,c⟩,e⟩,mode,_,sel⟩ := hc
  have result := select_sound side sel
  have okV : TinyNative.Cap.allowed Native.table V = true := by
    rcases side with eq|eq
    · rw [eq]; exact left
    rw [eq]; exact right
  obtain ⟨vs,vu,_⟩ := allowed_ok okV
  have vf : Tiny.Pole.Fits V (actual V) := fun _ _ => rfl
  obtain ⟨hs,hu,_⟩ := allowed_ok a
  obtain ⟨_,_,jb⟩ := allowed_ok f
  obtain ⟨hv,hx,he⟩ := packed c
  have hf : Tiny.Pole.Fits W (actual W) := fun _ _ => rfl
  have rk (i j) := (Tiny.Arch.Orbit.averaged_nn hn i j).trans (mix i j)
  obtain ⟨r₀,d⟩ := choose_ratio h (of_decide_eq_true c₀)
  let p' := (boost r₀ p₀).funded (contract W (amplify r₀ credit))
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
  have old := Downwind.transfer hn vs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hlo := Rise.amplify_nonneg d.pos hl
  have hg := Tiny.Arch.Directed.funded_cross (First.Inland.Endpoint.enlarge leW old) hu (fun i j => (rk i j).trans (leW i j)) hs hf hlo
  have hd : Account r₀ p p' := Rise.account r₀ W credit p₀
  have cle : Rise.Seen r₀ (Tiny.Arch.Directed.net Q p') (A \ rejected fan Q.T g r₀ P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact Rise.cover (fan := fan) h d hd k ok b hv h'.meas (fun _ hy => hy.2)
  have kept := Rise.sparse d.one cle hx hg hu hs hf (Rise.seed_ok d.one hg) n
  exact Truss.finish d.one kept hl e result old vu rk vs vf hu hs hf leW (Tiny.Arch.Directed.net_meas hm _)

end Truss

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball
