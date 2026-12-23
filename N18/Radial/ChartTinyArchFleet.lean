import N18.Radial.ChartTinyArchPeeled
import N18.Radial.ChartTinyDeltaBoard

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

theorem verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U : Cells} {n m : ℕ} {z : Values}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ actual U i j) (hm : Measurable Q.f)
    (hc : Quick.check (boardDesk U g r P) n m z = true) :
    (∀ i j, actual U i j = actual U j i) ∧
    ∀ A, Obstruction (actual U) Q.f A → False := by
  let p := paidOut U g P
  let bs := retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  change (TinyNative.Cap.allowed Native.table U && checkCharge p &&
    xs.all Clip.ok && optimize U ((Quick.peel Pole.tariff U n
      (seed Wing.capacity) xs).map Clip.decode) m z) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := hc
  obtain ⟨hs,hu,hb⟩ := Cap.FastCheck.allowed_ok a
  obtain ⟨w,v,g'⟩ := optimize_ok e
  obtain ⟨hp,ha⟩ := charge_ok b
  obtain ⟨hv,hx,he⟩ := packed c
  have hf : Fits U (actual U) := fun _ _ => rfl
  refine ⟨hs,?_⟩
  intro A hA
  have h' := precharge h ok hu hs hn hb hf hA
  have z : Covered (due Q p) (A \ omitted Q.T g P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact retained_covered h k ok hp ha hv hA.meas
  exact (peeled z hx h' hu hs hf (seed_ok h') n).final g' h' hu hn hs hf
    (due_meas hm _) (due_int ..)

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
