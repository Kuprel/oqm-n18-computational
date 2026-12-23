import N18.Radial.ChartLatitudeQuoteEnds
import N18.Radial.ChartMidDispatchIsleCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.IsleFinance
open Mesh Chart.Lattice Bank Pay Fast.Refine Chart.North First First.Rules


variable {n : ℕ}

def verify (L : Layout) (z : Fast.Refine.Latitude.Isle.Spec L.rows L.cols) (s : ℕ) (X : Base.Data L) (H : Fast.Cache 13 Fast.Word)
    (pay : ByRule.Rule n) (A : Fixed.ArrayK) (depth : ℕ) :=
  let B := Fast.Refine.Latitude.Isle.account z (Base.prepare L X 0 false depth) H pay
  B.verify (allowance (Fast.board L)) (Fast.formMarket A) 13500 (First.fits s 0 0 0)


structure Ticket (ps : List Offers.Patch) (r : ℝ) (F : Field) : Prop where
  checked : ∃ (L : Layout) (z : Fast.Refine.Latitude.Isle.Spec L.rows L.cols) (s n depth : ℕ) (a : Fin 13 → ℝ) (H : Fast.Cache 13 Fast.Word)
    (X : Base.Data L) (V : ByRule.Rule n) (A : Fixed.ArrayK),
    (∀ i, L.dy i ≤ rad s) ∧ Pay.Matrix A r ps ∧ Base.Lower L (Base.read L X) F ∧
    Ground L a F ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, (H.get i).interval.Holds (a i)) ∧
    Pays V ∧ X = z.result ∧ verify L z s X H V A depth = true

variable {l r u a : ℝ} {ps : List Offers.Patch} {d : Table → ℝ} {F : Field} {E : Set Frame}

theorem atEnd (v : Ticket ps a F) (hr : a ∈ Icc (0:ℝ) 1)
    (M : Model ps r d F) (hE : Shape E) (W : Set Table) (hw : MeasurableSet W)
    (e : Offers.northTag ⁻¹' W = E) : deficit ps a F W ≤ 0 := by
  obtain ⟨L,z,s,n,depth,c,H,X,V,A,hs,h,hl,hg,ha,he,hp,eqX,hv⟩ := v.checked
  have hi := M.int.congr M.exactness.ae
  have hu := (integral_congr_ae M.exactness.ae).symm.trans M.unit
  have w : NorthSize.q (Offers.northTag ⁻¹' W) ∈ Icc (rad 0) (rad 13500) := by
    rw [e]
    norm_num [rad]
    exact ⟨(NorthSize.range _).1,hE.2.1⟩
  have hz := First.Basal.chargeIsle z hp depth eqX hl hi hg ha he W
  have j := First.Basal.priced L _ hs h hr M.checks hi hu (l:=0) (γ:=0) (η:=0) (q:=13500) hv hw w
  simp only [First.net,show rad 0 = 0 by norm_num [rad],zero_mul,sub_zero,
    Rat.cast_zero,neg_zero] at j
  exact j hz

theorem bothEnds (lo : Ticket ps l F) (hi : Ticket ps u F) (hl : l ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc l u)
    (M : Model ps r d F) (hE : Shape E) : Offers.meets r ps d E := by
  intro W hw e
  apply (M.deficit_le hw).mp
  let Y := Offers.slices W
  let g := Offers.jointSum false (Y true true) Y ps -
    Offers.jointSum true (Y true true) Y Offers.lowPairs
  have eq (x y : ℝ) : deficit ps x F W - deficit ps y F W = (x-y)*g := by
    unfold deficit Offers.coupled g Y blend
    ring
  rcases le_total g 0 with t|t
  · refine le_trans ?_ (atEnd lo hl M hE W hw e)
    rw [← sub_nonpos,eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.1) t
  · refine le_trans ?_ (atEnd hi hu M hE W hw e)
    rw [← sub_nonpos,eq]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) t

end Chart.Latitude.IsleFinance
end
end N18.Interpolation.LabelLaw.Ball
