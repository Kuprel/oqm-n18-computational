import N18.Radial.ChartLatitudeTierProof
import N18.Radial.ChartFirstBasalFinance
import N18.Radial.ChartFirstAnisoCachedProof
import N18.Radial.ChartTinySparse
import N18.Radial.ChartNorthCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Aligned
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine Chart.North First First.Rules

variable {s n : ℕ} {L : Layout} {A : Fixed.ArrayK} {F : Field} {a : Fin 13 → ℝ}
    {X : Base.Data L} {H : Fast.Cache 13 Fast.Word}
    {r : ℝ} {ps : List Offers.Patch} {E : Set Frame}

def verify (s : ℕ) (L : Layout) (X : Base.Data L) (H : Fast.Cache 13 Fast.Word)
    (pay : ByRule.Rule n) (A : Fixed.ArrayK) (depth : ℕ) :=
  let B := Fast.Refine.Latitude.Basal.collect (Base.prepare L X 0 false depth) H pay
  B.verify (allowance (Fast.board L)) (Fast.formMarket A) 13500 (First.fits s 0 0 0)

theorem verified {depth : ℕ} {pay : ByRule.Rule n} (good : Pays pay) {d : Table → ℝ}
    (hs : ∀ i, L.dy i ≤ rad s) (h : Pay.Matrix A r ps)
    (hl : Base.Lower L (Base.read L X) F) (hg : Ground L a F)
    (ha : ∀ i, 0 ≤ a i) (he : ∀ i, (H.get i).interval.Holds (a i))
    (hv : verify s L X H pay A depth = true)
    (M : Model ps r d F) (hE : Shape E) : Offers.meets r ps d E := by
  have hi := M.int.congr M.exactness.ae
  have hu := (integral_congr_ae M.exactness.ae).symm.trans M.unit
  intro W hw e
  apply (M.deficit_le hw).mp
  have w : NorthSize.q (Offers.northTag ⁻¹' W) ∈ Icc (rad 0) (rad 13500) := by
    rw [e]
    norm_num [rad]
    exact ⟨(NorthSize.range _).1,hE.2.1⟩
  have hz := First.Basal.chargeRule good depth hl hi hg ha he W
  have j := First.Basal.priced L _ hs h M.rate M.checks hi hu (l:=0) (γ:=0) (η:=0) (q:=13500) hv hw w
  simp only [First.net,show rad 0 = 0 by norm_num [rad],zero_mul,sub_zero,
    Rat.cast_zero,neg_zero] at j
  exact j hz

end Chart.Latitude.Aligned
end
end N18.Interpolation.LabelLaw.Ball
