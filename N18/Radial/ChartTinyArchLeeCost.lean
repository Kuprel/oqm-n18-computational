import N18.Radial.ChartTinyArchLeeLink

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Downwind
open Threshold
variable {ps : List Patch} {r : ℝ} {K : Bank.Rates} {A : Set Table}

theorem transfer {d : Table → ℝ}
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, Arch.Orbit.averaged (Bank.both r ps) i j ≤ K i j)
    (ha : Obstruction (Bank.both r ps) d A) :
    Obstruction K d A := by
  have hk (i j) := (Arch.Orbit.averaged_nn hn i j).trans (hu i j)
  have e : ∀ i j, Bank.both r ps i j = Bank.both r ps j i := fun _ _ => add_comm _ _
  have h := link_kernel mark_nn mark_meas mark_int hn e
  have k := link_kernel mark_nn mark_meas mark_int hk hs
  refine ⟨ha.meas,ha.size,ha.mass,ha.bad.trans_le (Arch.Orbit.quadratic_le hn hs hu A),?_⟩
  intro x hx
  refine (ha.active x hx).trans ?_
  unfold masses
  rw [← link_integral mark_int,← link_integral mark_int]
  exact integral_mono (h.rows x).integrableOn (k.rows x).integrableOn fun y =>
    (Arch.Orbit.link_le r ps x y).trans (link_mono hu x y)

theorem support_price
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, rule (Bank.both r ps) i j ≤ K i j)
    (ha : ∀ᵐ x ∂tableLaw.restrict A, sheltered x) :
    quadratic (Bank.both r ps) (masses A) ≤ quadratic K (masses A) := by
  have hk (i j) := (rule_nn hn i j).trans (hu i j)
  have e : ∀ i j, Bank.both r ps i j = Bank.both r ps j i := fun _ _ => add_comm _ _
  have h := link_kernel mark_nn mark_meas mark_int hn e
  have k := link_kernel mark_nn mark_meas mark_int hk hs
  unfold masses
  rw [← link_cross mark_int h A,← link_cross mark_int k A,row_cross h,row_cross k]
  refine integral_mono_ae (row_int h A).integrableOn (row_int k A).integrableOn ?_
  filter_upwards [ha] with x hx
  refine integral_mono_ae (h.rows x).integrableOn (k.rows x).integrableOn ?_
  filter_upwards [ha] with y hy
  exact (bounded r ps hx hy).trans (link_mono hu x y)

end Downwind
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
