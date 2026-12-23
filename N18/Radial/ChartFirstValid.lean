import N18.Radial.ChartFirstDecisionProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Pool


def Valid (G : Engine) (B : Series.Block) (η : ℚ) (c t : ℕ) :=
  ∀ {Y : Profile} {ps : List Patch}, G.Sound Y ps → (G.d:ℝ) < 1 →
    ps.all Patch.check = true → ∀ {E : Set Table}, MeasurableSet E →
    NorthSize.q (northTag ⁻¹' E) ∈ Icc (27/2000:ℝ) (9/200) →
    Middle.row Y G.d ps E (Curvature.startProfile B.polar) (rad c) (Chord.angle t) ≤ -(η:ℝ)

def ForTilts (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ) (ts : List ℕ) :=
  ∀ t ∈ ts, Valid G B η c t

variable {G : Engine} {B : Series.Block} {η : ℚ} {c t : ℕ}

theorem ForTilts.of_first {ts : List ℕ} (h : First.ForTilts G B η c ts) :
    Pool.ForTilts G B η c ts := by
  intro t ht Y ps hg hu hp E ha hw
  exact (h t ht).row hg hu hp ha hw

theorem valid {s depth n γ : ℕ} {extra : Bool} {P : Fast.Sheet (n+1)}
    (hmax : c ≤ 70000) (hle : Pay.resolution c ≤ G.d) (ht : t ≤ 1000000) (hs : 0 < s)
    (he : Pool.verify (evaluate noLoss (Lattice.design s) (G.formula B) zero c t)
      P (G.A c) extra depth 13500 45000 γ η = true) : Valid G B η c t := by
  intro Y ps hg hu hp E ha hw
  have hc : rad c ∈ Icc 0 (G.d:ℝ) := by
    refine ⟨by unfold rad; positivity,?_⟩
    rw [← Pay.res_ok]
    exact Rat.cast_le.mpr hle
  have hd := hg.bias.1
  have hu' := Middle.normalization (Curvature.startProfile B.polar) Y hd hu hc (tilt_mem ht)
  have hr : rad c / G.d ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hc.1 hd.le,(div_le_one hd).mpr hc.2⟩
  have f : (G.formula B).Holds (point B.polar c t) G.q G.d ps :=
    Fixed.Series.Formula.setup_ok (point B.polar c t) G.q G.d hg.checked
  have hl := at_point_ok (L:=Lattice.design s) hg.matchQ hd.ne' f hmax ht
  rw [← evaluate_noLoss _ _ _ _ _ B.polar] at hl
  rw [Middle.row_eq ht]
  refine Pool.verify_ok hs (hg.rates c) hr hp hu'.1 hu'.2 hl he ha ?_
  rw [show rad 13500 = 27/2000 by norm_num [rad],
    show rad 45000 = 9/200 by norm_num [rad]]
  exact hw

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
