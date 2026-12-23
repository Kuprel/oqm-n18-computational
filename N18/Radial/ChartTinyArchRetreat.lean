import N18.Radial.ChartTinyArchCull

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


variable {d : Table → ℝ} {A : Set Table} {K : Bank.Rates} {U : Cells}
    {bs : List Block} {p c : Values}

theorem Covered.culled (h : Covered d A bs) (ha : Obstruction K d A)
    (v : ∀ i, quote K (masses A) i ≤ vector p i) :
    Covered d A (cull (roundValues p) bs) := by
  obtain ⟨D,h,z⟩ := h
  refine ⟨_,h.culled _,?_⟩
  filter_upwards [ae_restrict_mem ha.meas,z] with x hx hy
  exact ⟨hy,(ha.active x hx).trans (bill_mono (fun i => (v i).trans (round_ge p i)) x)⟩

theorem Covered.retreat (g : Covered d A bs) (ha : Obstruction K d A) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (h : Fits U K) (hc : Budget A c) (n : ℕ) :
    Covered d A (TinyNative.Delta.retreat Pole.tariff U n c bs) := by
  induction n generalizing c bs with
  | zero => exact g
  | succ n ih =>
    rw [TinyNative.Delta.retreat]
    exact ih (g.culled ha (cost_ok ha hu hs h (g.update hc))) (g.update hc)

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}

theorem finish (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hu : Cap.symm K) (hs : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (hb : Cap.bound K) (hf : Fits U K) (hm : Measurable Q.f)
    (hp : checkCharge (paidOut U g P) = true)
    (hv : checkBlocks (retained Native.table r g (paidOut U g P) (corridors P)) = true)
    {w v : Values} {n : ℕ}
    (cert : TinyNative.Delta.complete U w v (TinyNative.Delta.retreat Pole.tariff U n
      (seed Wing.capacity) (retained Native.table r g (paidOut U g P) (corridors P))) = true)
    (ha : Obstruction K Q.f A) : False := by
  have h' := precharge h ok hu hs hn hb hf ha
  obtain ⟨hp',ha'⟩ := charge_ok hp
  have g := retained_covered h k ok hp' ha' hv ha.meas
  exact (g.retreat h' hu hs hf (seed_ok h') n).final cert h' hu hn hs hf
    (due_meas hm _) (due_int ..)

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
