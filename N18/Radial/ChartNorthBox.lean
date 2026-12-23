import N18.Radial.ChartNorthRates
import N18.Radial.ChartFirstVertex

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Mesh Box First Fixed


variable {F : Jet} {A : Four → Fixed.Series.Enclosure} {B : Four → Interval}
    {m : Pair → ℤ} {x y a b : ℝ}

/-- A common bilinear minorant for a whole rectangle of biases and angles. -/
theorem signed_box (hf : F.Smooth) (ha : ∀ k, (A k).Contains F)
    (hb : ∀ k, (B k).Holds (F.val (Box.vertex k)))
    (hm : ∀ k : Four, m k.2 ≤ lowerWord (B k) (A k) 0)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (p : a ∈ Icc (0:ℝ) 1) (q : b ∈ Icc (0:ℝ) 1) :
    bilinear a b (real (m (false,false))) (real (m (false,true)))
      (real (m (true,false))) (real (m (true,true))) ≤ F.val (make x y a b) := by
  have z : ∀ k, real ((B k).a - 0) ≤ F.val (Box.vertex k) := by
    intro k
    rw [sub_zero]
    exact (hb k).1
  have h := signed_lower (B:=B) (loss:=fun _ => 0) (m:=fun k => m k.2) hf ha z hm
  have u := h.bound hx hy p q
  simp only [stencil, Mix.prod_value, Mix.const] at u
  simpa only [Mix.pair_value,bilinear] using u

def bottom (f : Pair → ℤ) :=
  min (min (f (false,false)) (f (false,true))) (min (f (true,false)) (f (true,true)))

theorem bottom_le (f : Pair → ℤ) (i : Pair) : bottom f ≤ f i := by
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;> simp [bottom]

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
