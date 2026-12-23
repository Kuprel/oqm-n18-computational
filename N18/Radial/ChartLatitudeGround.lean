import N18.Radial.ChartLatitudeStrips

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover
open Mesh Tiny North Fixed Fixed.Interval Fixed.Series


variable {L : Lattice.Layout} {C T : Pair} {polar : Bool}
    {p t : ℝ} {l : ℕ}

theorem rate_le (C T : Pair) (i : Fin 13) {t : ℝ}
    (phase : polar = true ↔ 99/100 ≤ t)
    (hp : 0 ≤ (rates C T polar).get i) (a : Bool) :
    real (clip ((rates C T polar).get i)) ≤
      real (((strip C T i).eval a (Slopes.pack .axis (Source.first t).data)
        (Slopes.pack .axis Source.outer.data)).a) := by
  apply real_le
  unfold clip
  rw [max_eq_right hp]
  apply (min_le_right _ _).trans
  simp only [rates,Fast.cache_ok,base_eq phase, floorRate]
  cases a
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem ground (hp : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (phase : polar = true ↔ 99/100 ≤ t)
    (hc : bias p ∈ Icc (rad C.1) (rad C.2)) (hy : t ∈ Icc (rad T.1) (rad T.2))
    (hl : rad l ≤ bias p) :
    Ground L (weight (rates C T polar) l) (surface wide (7/100) (bias p) t) := by
  intro v R h hr
  split
  · next e =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    rw [a,b]
    let i := v.2.1.1
    have f : (strip C T i).Fits (state hp ht) R :=
      ⟨width_ok hc,width_ok hy,heights_ok (v:=v) h⟩
    let n := (rates C T polar).get i
    change 2*real (clip n)*rad l*Hats.height R ≤ _
    rcases le_total 0 n with hn|hn
    · refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) (clip_range n).1))
        hr.height.1.le).trans (floor_improved hp ht hr (clip_range n) ?_)
      exact fun j => f.strong j hr (rate_le C T i phase hn j)
    · have z : clip n = 0 := by rw [clip,max_eq_left hn]; decide
      rw [z,real_zero,mul_zero,zero_mul,zero_mul]
      exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)

end Chart.Latitude.Cover
end
end N18.Interpolation.LabelLaw.Ball
