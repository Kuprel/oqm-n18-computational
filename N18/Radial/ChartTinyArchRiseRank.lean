import N18.Radial.ChartTinyArchRiseAssign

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

theorem limited_price {m : Rank.Model} {l : ℤ} {s : Rank.Segment} {x : ℝ}
    (hq : 0 < vq) (g : Cover d D (lengthen vq bs)) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ t ∂tableLaw.restrict A, t ∈ D)
    (hc : ∀ i, 0 ≤ vector c i) (hm : ∀ i, 0 < vector m.D i)
    (hr : ∀ i, 0 < vector (Reserve.charges c bs w) i)
    (hx : 0 ≤ x) (hl : (l:ℝ) ≤ TinyNative.Delta.scale*x) (hh : 0 < s.high → (TinyNative.Delta.scale:ℝ)*x ≤ s.high)
    (ok : every (fun i => (TinyNative.Delta.entry (Curve.tables bs w m.D c) i).stable.valid) = true)
    (h : TinyNative.Delta.Bound.passed Pole.tariff m w (Reserve.charges c bs w) (Curve.tables bs w m.D c) l s = true) (i : Axis) :
    let n := Credit.residual (normalized vq A) (vector c)
    vector m.D i * n i ^ 2 + 2*x*(vector m.u i-(s.eta:ℝ)*sizeFee true i.1)*n i ≤
    vector w i * shareBy vq d A w i +
      (toQ (TinyNative.Delta.entry (TinyNative.Delta.Bound.marks Pole.tariff m w (Reserve.charges c bs w) (Curve.tables bs w m.D c) l s) i):ℝ) * x^2 := by
  let r := Reserve.charges c bs w
  let v := TinyNative.Delta.entry m.u i - s.eta * TinyNative.Delta.tariff Pole.tariff true i.1
  let es := Curve.tables bs w m.D c
  let f := TinyNative.Delta.Bound.marks Pole.tariff m w r es l s
  let q := Curve.marks Pole.tariff m.u es l s
  dsimp only [TinyNative.Delta.Bound.passed] at h
  have hh₁ : every (fun i => decide (0 ≤ TinyNative.Delta.entry f i)) = true := ((Bool.and_eq_true ..).mp h).1
  have he : TinyNative.Delta.entry f i =
      min (TinyNative.Delta.entry q i) (TinyNative.Delta.Bound.broad
      (TinyNative.Delta.entry w i) (TinyNative.Delta.entry m.D i) (TinyNative.Delta.entry r i) v) := by
    unfold f
    simp only [TinyNative.Delta.Bound.marks,entry_create,entry_face]
    rfl
  have hn : 0 ≤ TinyNative.Delta.entry f i := of_decide_eq_true (every_ok hh₁ i)
  rw [he,le_min_iff] at hn
  have nn : 0 ≤ Credit.residual (normalized vq A) (vector c) i := le_max_left ..
  have ha := broad_ok (w := TinyNative.Delta.entry w i) (v := v) (d := TinyNative.Delta.entry m.D i) (r := TinyNative.Delta.entry r i)
    hn.2 (hw i).le hx nn (hr i) (Rise.assign_bound hq g hw hd hi sub hc hr i)
  rw [show (v:ℝ) = vector m.u i-(s.eta:ℝ)*sizeFee true i.1 by
    simp only [v,Rat.cast_sub,Rat.cast_mul,tariff_exact,vector]] at ha
  rw [he]
  exact choose_min (Rise.single_price hq g hw hd hi sub hc hm hx hl hh ok i hn.1) ha

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
