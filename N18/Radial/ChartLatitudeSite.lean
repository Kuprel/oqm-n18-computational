import N18.Radial.ChartLatitudeTicket

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Aligned
open Mesh Chart.Series Real


def singleton (u : Cell) (dc dt : ℕ) : Block :=
  ⟨u.tilt.1,u.tilt.2,u.bias.1,u.bias.2,u.pole,dc,dt,[u.tilt.2],[u.bias.2]⟩

theorem singleton_range {u : Cell} {dc dt : ℕ}
    (h : (singleton u dc dt).valid = true) : Range u (singleton u dc dt) := by
  rw [Block.valid,Bool.and_eq_true,Bool.and_eq_true] at h
  have hx : Series.near u.tilt.1 u.tilt.2 dt = true :=
    (Bool.and_eq_true_iff.mp h.1.2).1
  have hy : Mesh.step u.bias.1 u.bias.2 dc = true :=
    (Bool.and_eq_true_iff.mp h.2).1
  exact ⟨rfl,List.mem_cons_self,List.mem_cons_self,
    ⟨sub_nonneg.mpr (step_spec hy).1,(step_spec hy).2⟩,
    ⟨sub_nonneg.mpr (near_spec hx).1,(near_spec hx).2⟩⟩

theorem box_paid {u : Cell} {dc dt : ℕ} (valid : (singleton u dc dt).valid = true)
    (hc : Aligned.Closed (singleton u dc dt) u)
    {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (phase : u.pole = true ↔ 99/100 ≤ t)
    (b : bias p ∈ Icc (rad u.bias.1) (rad u.bias.2))
    (k : t ∈ Icc (rad u.tilt.1) (rad u.tilt.2)) (he : Shape E) :
    Bridge.paid hp h.2 ht E := by
  obtain ⟨x,hx,ex⟩ := Series.exists_blend b
  have q : arcsin t ∈ Icc (angle u.tilt.1) (angle u.tilt.2) :=
    ⟨arcsin_le_arcsin k.1,arcsin_le_arcsin k.2⟩
  obtain ⟨y,hy,ey⟩ := Series.exists_blend q
  exact Aligned.paid hp h ht ⟨phase,x,y,hx,hy,ex,ey⟩ (singleton_range valid) hc he

end Chart.Latitude.Aligned
end
end N18.Interpolation.LabelLaw.Ball
