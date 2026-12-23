import N18.Radial.ChartMidMeridianHarborCap

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1150000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace Harbor

structure Range where
  l : ℚ
  d : ℚ
  e : ℚ
  r : ℚ

def accepts (P : PatchBox) (q : Range) :=
  valid P && P.check q.l (-1) 1 && P.check q.d (-1) (-1) &&
    P.check q.e 1 1 && P.check q.r 1 (-1)

variable {P : PatchBox} {T : Tilt} {q : Range}

theorem limits (h : P.contains T) (hc : accepts P q = true) :
    valid P = true ∧ (T.starRotation false).h ∈ Icc (q.l:ℝ) q.d ∧
      (T.starRotation true).h ∈ Icc (q.e:ℝ) q.r := by
  simp only [accepts,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hv,a⟩,b⟩,c⟩,d⟩ := hc
  have e := PatchBox.compare h a
  have f := PatchBox.compare h b
  have g := PatchBox.compare h c
  have k := PatchBox.compare h d
  refine ⟨hv,⟨?_,?_⟩,?_,?_⟩
  · rw [Tilt.starRotation]
    apply (le_div_iff₀ (T.den_pos false)).mpr
    norm_num [Tilt.den,sign] at e ⊢
    linarith only [e]
  · rw [Tilt.starRotation]
    apply (div_le_iff₀ (T.den_pos false)).mpr
    norm_num [Tilt.den,sign] at f ⊢
    linarith only [f]
  · rw [Tilt.starRotation]
    apply (le_div_iff₀ (T.den_pos true)).mpr
    norm_num [Tilt.den,sign] at g ⊢
    linarith only [g]
  rw [Tilt.starRotation]
  apply (div_le_iff₀ (T.den_pos true)).mpr
  norm_num [Tilt.den,sign] at k ⊢
  linarith only [k]


def window (q : Range) (A B : ℚ) : Window := ⟨q.d,q.e,A,B⟩

def amount (P : PatchBox) (q : Range) (ss : Sheet) (b : Bool) (i : Axis) (A B : ℚ) :=
  let z := window q A B
  cap P z (costs z b i q.l ss)

theorem transit_fee {ss : Sheet} (h : P.contains T) (hc : accepts P q = true)
    (hf : fits q.r q.l ss = true) (b : Bool) (i : Axis) (A B : ℚ) :
    field b (T.starRotation true).h i q.l ss - field b (T.starRotation false).h i q.l ss ≤
      T.c * amount P q ss b i A B := by
  obtain ⟨hv,⟨hl,hd⟩,⟨he,hr⟩⟩ := limits h hc
  have hle : (T.starRotation false).h ≤ (T.starRotation true).h := by
    rw [← sub_nonneg,span_star]
    exact mul_nonneg T.bias.1 (reach_nn _)
  let z := window q A B
  let p := costs z b i q.l ss
  have a := lower z b i hf ⟨hl,hle.trans hr⟩ hd
  have u := upper z b i hf ⟨hl.trans hle,hr⟩ he
  have s := shift_bound h hv z
  apply le_trans _ (fee_bound z p h hv)
  dsimp only [limit,p]
  linarith only [a,u,s]

end Harbor
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
