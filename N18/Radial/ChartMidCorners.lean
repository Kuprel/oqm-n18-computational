import N18.Radial.ChartMidAngular

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh

variable {s a b z l r x M C : ℝ} {p : V 8}

theorem same_ceiling {t A B : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : A ≤ C) (hb : B ≤ C) : blend t A B ≤ C :=
  (blend_mono ht ha hb).trans_eq (by unfold blend; ring)

theorem vertical (hz : z ∈ Icc l r)
    (hl : interp s p l x ≤ C) (hr : interp s p r x ≤ C) : interp s p z x ≤ C := by
  obtain ⟨u,hu,rfl⟩ := Series.exists_blend hz
  exact le_trans (by unfold interp blend; apply le_of_eq; ring) (same_ceiling hu hl hr)

theorem corner_bound (hs : |s| = 1) (hm : ∀ i, bend p i ≤ M)
    (hz : z ∈ Icc (0:ℝ) 1) (hw : z ∈ Icc l r) (hx : x ∈ Icc a b)
    (ha : interp s p l a ≤ C) (hb : interp s p l b ≤ C)
    (hc : interp s p r a ≤ C) (hd : interp s p r b ≤ C) :
    interp s p z x ≤ C + M*(b-a)^2/8 := by
  have h := hx.1.trans hx.2
  obtain ⟨u,hu,rfl⟩ := Series.exists_blend hx
  exact (interp_chord hs hu h hm hz).trans
    (add_le_add (same_ceiling hu (vertical hw ha hc) (vertical hw hb hd)) le_rfl)

theorem Strip.waves_dot_eq (L : Strip) (s : ℝ) (p : V 8) (x y : ℝ) :
    s * Shells.inner (L.waves x y) p = interp s p (L.z (Real.sin x)) y := by
  rw [Shells.inner,expand8,Fin.sum_univ_two,interp,rowSum,rowSum,blend]
  simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib,waves_eq,shape,
    one_ne_zero,if_false,if_true]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem Strip.waves_head (L : Strip) (s : ℝ) (p : V 9) (x y v : ℝ)
    (h : p 0 = -1) :
    s * Shells.inner (head v (L.waves x y)) p =
      interp s (tail p) (L.z (Real.sin x)) y - s*v := by
  rw [inner_comm,head_dot,h,inner_comm (tail p),← L.waves_dot_eq s]
  ring

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
