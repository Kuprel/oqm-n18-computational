import N18.Radial.ChartTinyArchCondensedFinish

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

theorem condensed_verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U : Cells} {n m : ℕ} {z credit : Values} {beta : ℚ} {ss : List Rank.Segment}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ actual U i j) (hm : Measurable Q.f)
    (hc : TinyNative.Delta.Condensed.check (boardDesk U g r P) credit n m z beta ss = true) :
    (∀ i j, actual U i j = actual U j i) ∧
    ∀ A, Obstruction (actual U) Q.f A → False := by
  let p₀ := paidOut U g P
  let p := Split.early p₀ (contract U credit)
  let bs := retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  rw [TinyNative.Delta.Condensed.check,precompute_eq] at hc
  change (TinyNative.Cap.allowed Native.table U &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry credit i)) && checkCharge p &&
    xs.all Clip.ok && TinyNative.Delta.Condensed.valid U Pole.tariff credit ((Quick.runPeel Pole.tariff U n
      (seed Wing.capacity) xs).map Clip.decode) m z beta ss) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨a,h₀⟩,b⟩,c⟩,e⟩ := hc
  obtain ⟨hs,hu,hb⟩ := Cap.FastCheck.allowed_ok a
  obtain ⟨hp,ha⟩ := charge_ok b
  obtain ⟨hv,hx,he⟩ := packed c
  have hf : Fits U (actual U) := fun _ _ => rfl
  refine ⟨hs,?_⟩
  intro A hA
  have h' := precharge h ok hu hs hn hb hf hA
  have hl (i : Axis) : 0 ≤ vector credit i :=
    Rat.cast_nonneg.mpr (of_decide_eq_true (every_ok h₀ i))
  have hg := Credit.weakened h' hu hn hs hf hl
  have z : Covered (due Q p) (A \ omitted Q.T g P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact retained_covered h k ok hp ha hv hA.meas
  exact Credit.condensed_finish (sparse z hx hg hu hs hf (seed_ok hg) n) hl e h' hu hn hs hf
    (due_meas hm _)

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
