import N18.Radial.ChartTinyArchRetreat
import N18.Radial.ChartTinyDeltaDesk

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


theorem optimize_ok {U : Cells} {bs : List Block} {m : ℕ} {z : Values}
    (h : optimize U bs m z = true) :
    ∃ w p, TinyNative.Delta.complete U w p bs = true := by
  let w := refineWeights U bs m z
  exact ⟨w,perron U w (charges bs w),h⟩

def boardDesk (U : Cells) (g : Base) (r : TinyNative.Delta.Rates) (P : Route) : Desk :=
  ⟨Native.table,U,Pole.tariff,Wing.capacity,g,r,corridors P⟩

open Cap.FastCheck (actual)
theorem verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U : Cells} {n m : ℕ} {z : Values}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ actual U i j) (hm : Measurable Q.f)
    (hc : (boardDesk U g r P).valid n m z = true) :
    (∀ i j, actual U i j = actual U j i) ∧
    ∀ A, Obstruction (actual U) Q.f A → False := by
  let p := paidOut U g P
  let bs := retained Native.table r g p (corridors P)
  change (TinyNative.Cap.allowed Native.table U && checkCharge p &&
    checkBlocks bs && optimize U (TinyNative.Delta.retreat Pole.tariff U n
      (seed Wing.capacity) bs) m z) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := hc
  obtain ⟨hs,hu,hb⟩ := Cap.FastCheck.allowed_ok a
  obtain ⟨w,v,g'⟩ := optimize_ok e
  exact ⟨hs,fun _ ha => finish h k ok hu hs hn hb (fun _ _ => rfl) hm b c g' ha⟩

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
