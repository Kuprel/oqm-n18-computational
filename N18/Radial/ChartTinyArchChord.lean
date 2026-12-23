import N18.Radial.ChartTinyArchAngle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta Real


open Fixed Fixed.Interval

structure Calibrated (A : Arc) (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : b ≤ 1
  mono : a ≤ b
  span : A.span.interval.Holds (b-a)
  fst : A.first.interval.Holds (first a b)
  snd : A.second.interval.Holds (second a b)

theorem chord_two {n i : ℕ} (hi : i < 2^n) :
    ((((sineTwice (TinyNative.Delta.cosine n (i+1))).sub (sineTwice (TinyNative.Delta.cosine n i))).prod piInv).half).interval.Holds
      (chord 2 (Dyadic.grid n i) (Dyadic.grid n (i+1))) := by
  have hl := sine_two (Dyadic.grid_range hi.le) (cosine_ok hi.le)
  have hu := sine_two (Dyadic.grid_range (Nat.succ_le_of_lt hi)) (cosine_ok (Nat.succ_le_of_lt hi))
  have h := ((hu.sub hl).mul pi_inv).half
  simp only [Fast.Word.half_ok,Fast.Word.prod_ok,Fast.Word.sub_ok,chord,div_eq_mul_inv,mul_inv_rev]
  convert h using 1
  ring

theorem chord_four {n i : ℕ} (hi : i < 2^n) :
    ((((sineFour (TinyNative.Delta.cosine n (i+1))).sub (sineFour (TinyNative.Delta.cosine n i))).prod piInv).half.half).interval.Holds
      (chord 4 (Dyadic.grid n i) (Dyadic.grid n (i+1))) := by
  have hl := sine_four (Dyadic.grid_range hi.le) (cosine_ok hi.le)
  have hu := sine_four (Dyadic.grid_range (Nat.succ_le_of_lt hi)) (cosine_ok (Nat.succ_le_of_lt hi))
  have h := (((hu.sub hl).mul pi_inv).half).half
  simp only [Fast.Word.half_ok,Fast.Word.prod_ok,Fast.Word.sub_ok,chord,div_eq_mul_inv,mul_inv_rev]
  convert h using 1
  ring

theorem calibrated {n i : ℕ} (hi : i < 2^n) :
    Calibrated (TinyNative.Delta.arc n i) (Dyadic.grid n i) (Dyadic.grid n (i+1)) := by
  let a := Dyadic.grid n i
  let b := Dyadic.grid n (i+1)
  have hd : (TinyNative.encode (1/2^n)).interval.Holds (b-a) := by
    rw [Native.coefficient_eq,show b-a=((1/2^n:ℚ):ℝ) by
      simp [a,b,Dyadic.grid,add_div]]
    exact Series.coefficient_ok _
  have hx := chord_two hi
  have hy := chord_four hi
  refine ⟨(Dyadic.grid_range hi.le).1,(Dyadic.grid_range (Nat.succ_le_of_lt hi)).2,
    Dyadic.grid_mono n (Nat.le_succ i),hd,?_,?_⟩
  · simp only [TinyNative.Delta.arc,Fast.Word.half_ok,Fast.Word.sub_ok,Fast.Word.prod_ok] at hx ⊢
    exact (hd.sub hx).half
  simp only [TinyNative.Delta.arc,Fast.Word.half_ok,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.add_ok,Fast.Word.two_ok] at hx hy ⊢
  convert ((((hd.two.add hd).sub hx.two.two).add hy).half.half.half) using 1
  unfold second a b
  ring

theorem longitude_window {n i : ℕ} :
    (TinyNative.Delta.arc n i).lon.interval = Dyadic.band n i (i+1) := by
  simp [TinyNative.Delta.arc,Dyadic.band,cosine_eq]

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
