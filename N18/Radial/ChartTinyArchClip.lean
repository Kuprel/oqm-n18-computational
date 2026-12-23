import N18.Radial.ChartTinyArchDirect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

structure CorrectClip (b : Clip) : Prop where
  basis : b.k = readBasis b.raw.e
  low : b.l = Quick.down b.raw.low
  high : b.u = Quick.down b.raw.high
  low_angle : rat b.k.x = b.raw.e.weights.low
  high_angle : rat b.k.y = b.raw.e.weights.high
  heights : ∀ x ∈ b.raw.e.caps, 0 ≤ x.2
  mass : ∀ j, 0 ≤ b.raw.e.mass.get j

theorem init_ok {b : Block} (h : (Quick.pack b).ok = true) :
    CorrectClip (Quick.pack b) ∧ Ordered b ∧ (Quick.pack b).decode = b := by
  rw [Clip.ok] at h
  obtain ⟨h₁,k⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨h₂,f⟩ := (Bool.and_eq_true ..).mp h₁
  obtain ⟨a,b',c,d,e⟩ := of_decide_eq_true h₂
  refine ⟨⟨rfl,rfl,rfl,d,e,fun x hx => of_decide_eq_true (List.all_eq_true.mp f x hx),
    fun j => of_decide_eq_true (List.all_eq_true.mp k j (List.mem_finRange _))⟩,⟨a,b'⟩,?_⟩
  change b.frac = 1 at c
  simp only [Clip.decode,Quick.pack,radix_one,← c]

theorem CorrectClip.change {b : Clip} (h : CorrectClip b) (f : ℤ) :
    CorrectClip {b with f := f} :=
  ⟨h.basis,h.low,h.high,h.low_angle,h.high_angle,h.heights,h.mass⟩

theorem CorrectClip.bound {b : Clip} (h : CorrectClip b) (p : Prices) :
    b.decode.e.upper (labels p) ≤ rat (b.k.upper p) := by
  have e : {readBasis b.raw.e with x := b.k.x, y := b.k.y} = b.k := by
    rw [← h.basis]
  have m := upper_le (e := b.raw.e) h.low_angle h.high_angle p
  rw [e] at m
  exact m

theorem price3_mul (x y z : ℤ) :
    price3 (x*y*z) = rat x * rat y * rat z := by
  rw [price3,cube,Quick.sq,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_mul,
    rat,rat,rat,div_mul_div_comm,div_mul_div_comm]
  rfl

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
