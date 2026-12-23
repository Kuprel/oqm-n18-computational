import N18.Radial.ChartTinyArchVaneBridge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed
open TinyNative.Delta.Quick Fleet Cap.FastCheck

theorem verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U M W : Cells} {n m : ℕ} {z credit beta : Values} {ss : List Rank.Segment}
    {s : ℝ} {ps : List Patch}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ Bank.both s ps i j) (hm : Measurable Q.f)
    (raw : ∀ i j, Bank.both s ps i j ≤ actual U i j)
    (full : ∀ i j, Bank.both s ps i j ≤ actual M i j)
    (mix : ∀ i j, Orbit.averaged (Bank.both s ps) i j ≤ actual W i j)
    (hc : check ⟨U,M,boardDesk W g r P⟩ credit n m z beta ss = true) :
    ∀ A, Obstruction (Bank.both s ps) Q.f A → False := by
  let p₀ := start U M g P
  let p := p₀.active (contract W credit)
  let bs := TinyNative.Delta.Directed.retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  rw [check_eq,slow,precompute_eq] at hc
  change (TinyNative.Cap.allowed Native.table M && TinyNative.Cap.allowed Native.table W &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) && p.check &&
    xs.all Clip.ok && Midpoint.valid W Pole.tariff credit ((Quick.runPeel Pole.tariff W n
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
  have h' := before h ok raw full ju js (fun i j => (hn i j).trans (full i j)) jb jf
    (fun _ _ => add_comm _ _) hn hA
  obtain ⟨B,sub,hB⟩ := after hm hn hs mix h'
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Directed.weakened hB hu hk hs hf hl
  have v : Covered (net Q p) B (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact retained_covered h k ok b hv hB.meas (fun _ hy => (sub hy).2)
  exact Directed.center_finish (Fleet.sparse v hx hg hu hs hf (seed_ok hg) n) hl e hB hu hk hs hf
    (net_meas hm _)

end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
