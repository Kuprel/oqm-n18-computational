import N18.Radial.ChartMidOrientation

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


/-- Common data for all mass intervals at a fixed tilt and bias. -/
structure Surface where
  ps : List Patch
  r : ℝ
  D : Field
  pairs : ps.all matchPair = true
  checked : ps.all Patch.check = true
  total : coupled r ps (slices Set.univ) = 1
  integrable : Integrable (realize D) tableLaw
  unit : (∫ x, realize D x ∂tableLaw) = 1

namespace Surface

variable (S : Surface)

/-- The test may work either with the cut or with its complement. -/
def Band (mass η : ℝ) :=
  ∃ (dual : Bool) (k m : ℕ) (F : Moment.Split 88 k m)
    (h : Table → ℝ) (loss l t R ε δ margin : ℝ),
    size dual mass ∈ Icc l t ∧
    F.q = qVec ∧
    (∀ i j, F.K i j = F.K j i) ∧
    0 ≤ δ ∧ (∀ i j, |kernel S.r S.ps i j - F.K i j| ≤ δ) ∧
    0 ≤ ε ∧ (∀ i j, |F.K i j - model F.U F.D F.q F.l i j| ≤ ε) ∧
    l1 F.b ≤ 16 ∧
    (∀ B, MeasurableSet B → Real.sqrt (normSq (pull F.U (cut B - F.b))) ≤ R) ∧
    Integrable h tableLaw ∧ h ≤ᵐ[tableLaw] realize S.D ∧
    1 - (∫ x, h x ∂tableLaw) ≤ loss ∧
    F.Cover tableLaw vector h dual (cut Set.univ) loss l R margin ∧
    F.Cover tableLaw vector h dual (cut Set.univ) loss t R margin ∧
    384*δ + 512*ε + η ≤ margin

variable {S : Surface}

theorem Band.valid {A : Set Table} (ha : MeasurableSet A) {η : ℝ}
    (h : S.Band (NorthSize.q (northTag ⁻¹' A)) η) :
    deficit S.ps S.r S.D A ≤ -η := by
  obtain ⟨dual,k,m,F,g,loss,l,t,R,ε,δ,margin,hs,hq,sym,hd,jk,he,km,hb,
    rad,hg,lo,err,left,right,paid⟩ := h
  let B := selected dual A
  have hB : MeasurableSet B := selected_meas dual ha
  have ht : Shells.inner F.q (cut B) ∈ Icc l t := by
    rw [hq,selected_size dual ha]
    exact hs
  have v := F.band sym he km (cut_l1 hB) hb (rad B hB) ht
    (left.test vector_finite S.integrable hg lo S.unit err B)
    (right.test vector_finite S.integrable hg lo S.unit err B)
  rw [oriented dual ha S.pairs S.checked S.total S.integrable S.unit]
  refine (F.orient (mass:=∫ x in B, realize S.D x ∂tableLaw) hd jk
    (cut_l1 hB) (cut_l1 MeasurableSet.univ) dual v).trans ?_
  linarith only [paid]

end Surface

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
