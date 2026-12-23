import N18.Radial.ChartTinyArchAssigned

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

open Finset TinyNative.Delta.Curve
variable {D A : Set Table} {d : Table → ℝ} {bs : List Block} {w c : Values}

def trace (m : Rank.Model) (A : Set Table) (c : Values) :=
  ∑ i, vector m.u i * Credit.residual (Cap.twin (masses A)) (vector c) i

theorem single_price {m : Rank.Model} {l : ℤ} {s : Rank.Segment} {x : ℝ}
    (g : Cover d D bs) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ t ∂tableLaw.restrict A, t ∈ D)
    (hc : ∀ i, 0 ≤ vector c i) (hm : ∀ i, 0 < vector m.D i)
    (hx : 0 ≤ x) (hl : (l:ℝ) ≤ TinyNative.Delta.scale*x) (hh : 0 < s.high → (TinyNative.Delta.scale:ℝ)*x ≤ s.high)
    (ok : every (fun i => (TinyNative.Delta.entry (Curve.tables bs w m.D c) i).stable.valid) = true)
    (i : Axis) (h : 0 ≤ TinyNative.Delta.entry (Curve.marks Pole.tariff m.u (Curve.tables bs w m.D c) l s) i) :
    let n := Credit.residual (Cap.twin (masses A)) (vector c)
    vector m.D i * n i ^ 2 + 2*x*(vector m.u i-(s.eta:ℝ)*sizeFee true i.1)*n i ≤
    vector w i * assigned d A w i +
      (toQ (TinyNative.Delta.entry (Curve.marks Pole.tariff m.u (Curve.tables bs w m.D c) l s) i):ℝ) * x^2 := by
  let v := TinyNative.Delta.entry m.u i - s.eta * TinyNative.Delta.tariff Pole.tariff true i.1
  have nn : 0 ≤ Cap.twin (masses A) i := by
    rw [← Cap.mid_total]
    exact integral_nonneg (Cap.mid_nn i)
  have hg := every_ok ok i
  have hb := h
  simp only [Curve.tables,Curve.marks,entry_create,entry_face,Curve.bundle,Rank.price] at hg hb
  have hp := curved (Rat.cast_pos.mp (hw i)) (Rat.cast_pos.mp (hm i))
    (Rat.cast_nonneg.mp (hc i)) hx hl hh nn (supported g hw hd hi sub i)
    (v := v) hg hb
  rw [show (v:ℝ) = vector m.u i-(s.eta:ℝ)*sizeFee true i.1 by
    simp only [v,Rat.cast_sub,Rat.cast_mul,tariff_exact,vector]] at hp
  simp only [Curve.tables,Curve.marks,entry_create,entry_face,Curve.bundle,Rank.price]
  exact hp

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
