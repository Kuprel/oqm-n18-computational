import N18.Radial.ChartTinyFocusPoint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 550000

namespace Patch

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

theorem root_eq (B : Patch) : B.band.k.root = B.L.ring.C.root := by
  change (Pole.Native.kind B.L.ring.C).root = _
  cases B.L.ring.C <;> rfl

theorem shift_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (B.cell.shift g (B.point g)).interval.Holds (B.L.shift T x.1.1) := by
  simp only [Shifted.Cell.shift,cell,root_eq,Fast.Word.prod_ok,Fast.Word.sub_ok,
    Fast.Word.flip_ok,Pole.Native.coefficient_eq]
  rw [B.L.shift_eq hx.1,← Circle.direction_eq,band,Arch.direction_eq]
  exact (h.1.flip (B.L.ring.C.direction B.L.ring.b)).mul ((z_ok h hg hx).sub
    ((h.2.1.flip B.L.e).mul (Series.coefficient_ok _)))

theorem available_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (B.cell.available g (B.point g)).interval.Holds (B.L.ring.y T x.1.1) := by
  rw [Shifted.Cell.available,Fast.Word.sub_ok,Fast.Word.prod_ok,Cap.FastCheck.bound_eq]
  have hy : (Cap.envelope B.F.l B.F.u).Holds (B.L.y T x.1.1) :=
    Cap.envelope_ok ⟨hx.2.2.1.1.le,hx.2.2.1.2⟩
  have hh := ((den_ok h B.L.choice).mul hy).sub (shift_ok h hg hx)
  rw [B.L.shift_eq hx.1,← B.L.available hg.1 hx.1] at hh
  exact hh

theorem original_ok (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    (B.cell.original g (B.point g)).interval.Holds (T.xi x.1.1) := by
  have er : B.cell.p.b.k.root = B.L.ring.C.root := B.root_eq
  rw [Shifted.Cell.original,Fast.Word.clamp_ok,Fast.Word.add_ok,Fast.Word.flip_ok,er,
    Pole.Native.coefficient_eq]
  have hi := T.xi_range x.1.1
  refine Holds.clamp ?_ ⟨hi.1,hi.2.trans T.k_le⟩
  rw [B.L.xi_eq]
  exact (Series.coefficient_ok _).add ((available_ok h hg hx).flip _)

theorem int_le {a b : ℤ} (h : real a ≤ real b) : a ≤ b := by
  exact_mod_cast (div_le_div_iff_of_pos_right unit_cast).mp h

theorem possible (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    B.cell.possible g (B.point g) B.L.ring.span = true := by
  have ha := available_ok h hg hx
  have hh : 0 ≤ Hats.height x.1.1 := abs_nonneg _
  have hw := Series.coefficient_ok B.L.ring.span
  rw [← Pole.Native.coefficient_eq] at hw
  apply decide_eq_true
  refine ⟨int_le ?_,int_le ?_,int_le ?_⟩
  · rw [real_zero]; exact hh.trans (raw_z h hg hx).2
  · rw [real_zero]; exact hx.1.2.1.1.trans ha.2
  exact ha.1.trans (hx.1.2.1.2.trans hw.2)

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
