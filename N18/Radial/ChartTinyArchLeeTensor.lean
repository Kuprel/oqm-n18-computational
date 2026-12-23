import N18.Radial.ChartTinyArchFunded
import N18.Radial.ChartTinyDeltaLee

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Downwind
open Finset

def roof (a b : ℝ) := max a ((a+b)/2)

theorem side {R S : Frame} (hr : Phase.x R ≤ 0) (hs : Phase.x S ≤ 0) (a b : ℝ) :
    Phase.tensor R S (fun i j => if i.1 = j.1 then a else b) ≤
      Phase.tensor R S (fun _ _ => roof a b) := by
  have h : 0 ≤ Phase.x R * Phase.x S := mul_nonneg_of_nonpos_of_nonpos hr hs
  have m (T : Frame) : |Phase.x T| ≤ 1 := by
    rw [← longitude_eq]; exact Real.abs_cos_le_one _
  have k : Phase.x R * Phase.x S ≤ 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul (m R) (m S) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [Phase.tensor_left R S (fun s t => if s = t then a else b),
    Phase.tensor_right R S (fun _ _ => roof a b)]
  simp only [Phase.average,← sum_mul,← mul_sum,Phase.widths_one,one_mul]
  simp [Phase.sideWeight,roof]
  rcases le_total a b with e|e
  · right; linarith only [mul_nonneg h (sub_nonneg.mpr e)]
  left; linarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr e)]

def mild (K : Bank.Rates) (i j : Axis) :=
  roof (K (i.1,true,i.2.2) (j.1,true,j.2.2)) (K (i.1,true,i.2.2) (j.1,false,j.2.2))

theorem angled (r : ℝ) (ps : List Patch) (k l : Fin 22) {R S : Frame}
    (hr : Phase.x R ≤ 0) (hs : Phase.x S ≤ 0) :
    Phase.tensor R S (fun i j => Bank.both r ps (k,i) (l,j)) ≤
      Phase.tensor R S (fun i j => mild (Bank.both r ps) (k,i) (l,j)) := by
  obtain ⟨a,b,u,h⟩ := Arch.Orbit.decomposed r ps k l
  have e (t : ℝ) : roof (a+t) (b+t) = roof a b + t := by
    rw [roof,roof,← max_add_add_right]
    congr 1
    ring
  simp only [mild,h,Bool.true_eq_false,if_true,if_false,e]
  rw [Phase.tensor_add,Phase.tensor_add]
  exact add_le_add (side hr hs a b) le_rfl

end Downwind
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
