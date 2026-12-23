import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartAdaptiveLastJoined
import N18.Radial.ChartAdaptiveResult
import N18.Radial.ChartOuterLarger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.Sector
open Mesh Batch Chart.Lattice Fixed.Series Chart.Series
open Curvature Threshold N18.Interpolation.LabelLaw.Ball.Offers

set_option maxHeartbeats 1200000

def TopsAbove (P : Chart.Series.Plan) (l δ : ℝ) :=
  Through P fun _ u => 5000 < u.bias.2 → (u.panel high (3/50)).UpperTest highPairs l δ

theorem placed {u : Chart.Series.Cell} {B : Block} {c t : ℝ}
    (hv : Place u c t) (hr : Range u B) (hc : 1/200 < c) : 5000 < u.bias.2 := by
  obtain ⟨_,x,_,hx,_,e,_⟩ := hv
  have h : c ≤ rad u.bias.2 := by
    rw [← e,Chart.Series.Cell.C,blend]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) hr.2.2.2.1.1]
  have h' := hc.trans_le h
  unfold rad at h'
  have g : (5000:ℝ) < u.bias.2 := by linarith
  exact_mod_cast g

theorem holds {P : Chart.Series.Plan} {c t l r : ℝ}
    (hg : P.valid 0 1000000 0 60000 = true)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (rad 0) (rad 60000))
    (hgt : 1/200 < c) (h : TopsAbove P l r)
    {f : Table → ℝ} (M : Model highPairs (c/(3/50)) f (Chart.surface high (3/50) c t))
    {E : Set Frame} (hq : NorthSize.q E ∈ Icc l r) : meets (c/(3/50)) highPairs f E := by
  have v : Through P fun B u => Range u B ∧
      (5000 < u.bias.2 → (u.panel high (3/50)).UpperTest highPairs l r) :=
    fun B hB a u b => ⟨b,h B hB a u b⟩
  obtain ⟨B,u,hi,hu,g⟩ := Through.apply v hg ht hc
  obtain ⟨x,y,hx,hy,hr,hf⟩ := hi.applies ht high (3/50)
  exact M.upper ⟨u.panel high (3/50),x,y,hx,hy,hr,hf,g (placed hi hu hgt)⟩ hq

structure Prices : Prop where
  second : ∀ B ∈ innerLow.leaves, Ready innerEngine 45000 85000 true B
  third : ∀ B ∈ innerMid.leaves, Ready innerEngine 85000 150000 true B

theorem Prices.low (p : Prices) : TopsAbove innerLow (9/200) (17/200) := by
  have h := upper Engine.inner p.second
  rw [show rad 45000 = 9/200 by norm_num [rad],show rad 85000 = 17/200 by norm_num [rad]] at h
  simpa only [TopsAbove,innerEngine,Rat.cast_div,Rat.cast_ofNat] using h

theorem Prices.mid (p : Prices) : TopsAbove innerMid (17/200) (3/20) := by
  have h := upper Engine.inner p.third
  rw [show rad 85000 = 17/200 by norm_num [rad],show rad 150000 = 3/20 by norm_num [rad]] at h
  simpa only [TopsAbove,innerEngine,Rat.cast_div,Rat.cast_ofNat] using h

end Chart.Adaptive.Sector
end
end N18.Interpolation.LabelLaw.Ball
