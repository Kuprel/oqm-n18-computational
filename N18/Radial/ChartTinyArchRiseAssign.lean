import N18.Radial.ChartTinyArchRiseGain

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Column TinyNative.Delta.Rank Finset TinyNative.Delta.Curve
variable {vq : ℚ} {D A : Set Table} {d : Table → ℝ} {bs : List Block} {w c : Values}

theorem assign_bound (hq : 0 < vq) (g : Cover d D (lengthen vq bs)) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ t ∂tableLaw.restrict A, t ∈ D)
    (hc : ∀ i, 0 ≤ vector c i) (hr : ∀ i, 0 < vector (Reserve.charges c bs w) i)
    (i : Axis) :
    (Credit.residual (normalized vq A) (vector c) i)^2 ≤
      vector (Reserve.charges c bs w) i * shareBy vq d A w i := by
  refine square_cost (hr i) ?_
  intro a ha
  let es := events (bids bs w) i
  have z : vector (Reserve.charges c bs w) i =
      (toQ (Reserve.score (TinyNative.Delta.entry c i) es):ℝ) := by
    rw [Reserve.charges,vector_create]
    rfl
  have hp := hr i
  rw [z,toQ_real] at hp
  have hg : 0 < Reserve.score (TinyNative.Delta.entry c i) es := by
    have hv := (lt_div_iff₀ scale_pos).mp hp
    rw [zero_mul] at hv
    exact_mod_cast hv
  have hx : 0 ≤ TinyNative.Delta.entry c i := Rat.cast_nonneg.mp (hc i)
  rw [z]
  exact (Rise.supported hq g hw hd hi sub i a ha).trans (Credit.relief_fee hx hg ha)
  
theorem single_price {m : Rank.Model} {l : ℤ} {s : Rank.Segment} {x : ℝ}
    (hq : 0 < vq) (g : Cover d D (lengthen vq bs)) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ t ∂tableLaw.restrict A, t ∈ D)
    (hc : ∀ i, 0 ≤ vector c i) (hm : ∀ i, 0 < vector m.D i)
    (hx : 0 ≤ x) (hl : (l:ℝ) ≤ TinyNative.Delta.scale*x) (hh : 0 < s.high → (TinyNative.Delta.scale:ℝ)*x ≤ s.high)
    (ok : every (fun i => (TinyNative.Delta.entry (Curve.tables bs w m.D c) i).stable.valid) = true)
    (i : Axis) (h : 0 ≤ TinyNative.Delta.entry (Curve.marks Pole.tariff m.u (Curve.tables bs w m.D c) l s) i) :
    let n := Credit.residual (normalized vq A) (vector c)
    vector m.D i * n i ^ 2 + 2*x*(vector m.u i-(s.eta:ℝ)*sizeFee true i.1)*n i ≤
    vector w i * shareBy vq d A w i +
      (toQ (TinyNative.Delta.entry (Curve.marks Pole.tariff m.u (Curve.tables bs w m.D c) l s) i):ℝ) * x^2 := by
  let v := TinyNative.Delta.entry m.u i - s.eta * TinyNative.Delta.tariff Pole.tariff true i.1
  have nn : 0 ≤ normalized vq A i := by
    rw [normalized,← Cap.mid_total]
    exact div_nonneg (integral_nonneg (Cap.mid_nn i)) (Rat.cast_nonneg.mpr hq.le)
  have hg := every_ok ok i
  have hb := h
  simp only [Curve.tables,Curve.marks,entry_create,entry_face,Curve.bundle,Rank.price] at hg hb
  have hp := curved (Rat.cast_pos.mp (hw i)) (Rat.cast_pos.mp (hm i))
    (Rat.cast_nonneg.mp (hc i)) hx hl hh nn (Rise.supported hq g hw hd hi sub i)
    (v := v) hg hb
  rw [show (v:ℝ) = vector m.u i-(s.eta:ℝ)*sizeFee true i.1 by
    simp only [v,Rat.cast_sub,Rat.cast_mul,tariff_exact,vector]] at hp
  simp only [Curve.tables,Curve.marks,entry_create,entry_face,Curve.bundle,Rank.price]
  exact hp

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
