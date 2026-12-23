import N18.Radial.ChartTinyArchRoute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


theorem roots_null (T : Tilt) (w : Ring) :
    ∀ᵐ x ∂tableLaw, w.y T x.1.1 ≠ 0 := by
  apply table_ae
  intro s b
  have hm := ((Cap.whole w).strip T).mass (le_refl (0:ℝ))
  rw [sub_self,mul_zero] at hm
  have hu := hm.antisymm measureReal_nonneg
  rw [measureReal_eq_zero_iff] at hu
  refine ae_iff.mpr (measure_mono_null ?_ hu)
  intro R hR
  have he : w.y T R = 0 := not_not.mp hR
  exact ⟨⟨he.ge,he.le⟩,(rect_range T.rot R).2⟩

theorem no_roots (T : Tilt) :
    ∀ᵐ x ∂tableLaw, ∀ w ∈ Ring.all, w.y T x.1.1 ≠ 0 := by
  have h (ws : List Ring) : ∀ᵐ x ∂tableLaw, ∀ w ∈ ws, w.y T x.1.1 ≠ 0 := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      filter_upwards [roots_null T w,ih] with x hx hy
      exact List.forall_mem_cons.mpr ⟨hx,hy⟩
  exact h _

theorem plots_cover (T : Tilt) {P : Route} (h : usable P = true) :
    ∀ᵐ x ∂tableLaw, ∃ p ∈ plots P, x ∈ piece T p.b p.l p.u := by
  filter_upwards [no_roots T] with x hx
  obtain ⟨w,hw,he,hy⟩ := Ring.cover T x
  have h' : w.y T x.1.1 ∈ Ioc ((0:ℚ):ℝ) w.span := by
    rw [Rat.cast_zero]; exact ⟨lt_of_le_of_ne hy.1 (hx w hw).symm,hy.2⟩
  obtain ⟨s,hs,hv⟩ := reaches_hit (List.all_eq_true.mp h w hw) h'
  obtain ⟨j,hj,hθ⟩ := Dyadic.index s.n (rect_range T.rot x.1.1).2
  refine ⟨⟨⟨w,s.n,j⟩,s.l,s.u⟩,List.mem_flatMap.mpr ⟨w,hw,List.mem_flatMap.mpr
    ⟨s,hs,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩⟩,
    piece_mem ⟨?_,⟨hv.1.le,hv.2⟩,hθ⟩ hv.1⟩
  exact congrArg (fun z : Table => (z.1.2,z.2)) he

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
