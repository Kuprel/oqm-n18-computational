import N18.Radial.ChartFirstInlandSegment
import N18.Radial.ChartTinyArchPairFinish

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

open Cap.FastCheck (actual)
open N18.Interpolation.LabelLaw.Ball.Chart.First.Inland

theorem pair_verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U V L R : Cells} {n m : ℕ} {z credit : Values}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ actual V i j) (hm : Measurable Q.f)
    (hv : V = L ∨ V = R) (leK : ∀ i j, actual V i j ≤ actual U i j)
    (hc : Paired.check (boardDesk U g r P) L R credit n m z = true) :
    (∀ i j, actual V i j = actual V j i) ∧
    ∀ A, Obstruction (actual V) Q.f A → False := by
  let p₀ := paidOut U g P
  let p := Split.early p₀ (contract U credit)
  let bs := retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  let ys := (Quick.runPeel Pole.tariff U n (seed Wing.capacity) xs).map Clip.decode
  let es := ys.map (Reserve.adjust (Split.late (contract U credit)))
  let w := Reserve.steps U credit es m z
  let q := Reserve.charges credit es w
  rw [Paired.check,precompute_eq] at hc
  change (TinyNative.Cap.allowed Native.table U &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) && checkCharge p &&
    xs.all Clip.ok && (checkBlocks es &&
      (Paired.pin Native.table L w q && Paired.pin Native.table R w q))) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨a,h₀⟩,b⟩,c⟩,e,f₁,f₂⟩ := hc
  have hv' : Paired.pin Native.table V w q = true := by
    rcases hv with rfl|rfl
    · exact f₁
    exact f₂
  obtain ⟨v₁,v₂⟩ := (Bool.and_eq_true ..).mp hv'
  obtain ⟨hs,hu,hb⟩ := Cap.FastCheck.allowed_ok v₁
  obtain ⟨ms,mu,_⟩ := Cap.FastCheck.allowed_ok a
  obtain ⟨hp,ha⟩ := charge_ok b
  obtain ⟨vv,hx,he⟩ := packed c
  have hf : Fits U (actual U) := fun _ _ => rfl
  have vf : Fits V (actual V) := fun _ _ => rfl
  have mn (i j : Axis) := (hn i j).trans (leK i j)
  refine ⟨hs,?_⟩
  intro A hA
  have h' := Endpoint.shared h ok mu hs hn hb hf ms mn leK hA
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Credit.weakened (Endpoint.enlarge leK h') mu mn ms hf hl
  have cov : Covered (due Q p) (A \ omitted Q.T g P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact retained_covered h k ok hp ha vv hA.meas
  exact Credit.pair_finish (n:=m) (z:=z) (sparse cov hx hg mu ms hf (seed_ok hg) n) hl ⟨e,v₂⟩
    h' hu hn hs vf mu ms hf leK (due_meas hm _)

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
