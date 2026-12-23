import N18.Radial.ChartPlan

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Series
open Mesh Real

abbrev Side := ℕ × ℕ

structure Cell where
  pole : Bool
  bias : Side
  tilt : Side

def Cell.C (u : Cell) (x : ℝ) := blend x (rad u.bias.1) (rad u.bias.2)
def Cell.θ (u : Cell) (y : ℝ) := blend y (angle u.tilt.1) (angle u.tilt.2)

def Place (u : Cell) (c t : ℝ) :=
  (u.pole = true ↔ 99/100 ≤ t) ∧
   ∃ x y, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ u.C x = c ∧ u.θ y = arcsin t

def Range (u : Cell) (B : Block) :=
  u.pole = B.polar ∧ u.bias ∈ edges B.c₀ B.cs ∧ u.tilt ∈ edges B.t₀ B.ts ∧
  rad u.bias.2 - rad u.bias.1 ∈ Icc 0 (rad B.dc) ∧
  angle u.tilt.2 - angle u.tilt.1 ∈ Icc 0 (rad B.dt)

theorem exists_blend {a b z : ℝ} (hz : z ∈ Icc a b) :
    ∃ x ∈ Icc (0:ℝ) 1, blend x a b = z := by
  rcases (hz.1.trans hz.2).eq_or_lt with e|e
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    rw [blend,zero_mul,add_zero,sub_zero,one_mul]
    exact le_antisymm hz.1 (hz.2.trans e.ge)
  exact ⟨arm b a z,(ends e true).range hz,arm_blend e z⟩

set_option maxRecDepth 4096 in
theorem Block.place {B : Block} (h : B.valid = true) {c t : ℝ} (hi : B.owns c t) :
    ∃ u, Range u B ∧ Place u c t := by
  have ep := phase h hi
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨e,hT⟩,hC⟩ := h
  obtain ⟨ht,hb,hc,_⟩ := of_decide_eq_true e
  have hw : arcsin t ∈ Icc (angle B.t₀) (angle B.t₁) :=
    ⟨arcsin_le_arcsin hi.1.1,arcsin_le_arcsin hi.1.2⟩
  obtain ⟨w,hw₀,hz,hy⟩ := Series.cross (a:=B.t₀) (b:=B.t₁) (l:=B.ts) (d:=B.dt) (z:=arcsin t) (test:=Series.near) (f:=angle) near_spec hT (angle_lt ht hb) hw
  obtain ⟨v,hv₀,hr,hx⟩ := Series.cross (a:=B.c₀) (b:=B.c₁) (l:=B.cs) (d:=B.dc) (z:=c) (test:=Mesh.step) (f:=rad) step_spec hC (rad_mono hc) hi.2.1
  obtain ⟨x,h₁,e⟩ := exists_blend hr
  obtain ⟨y,h₂,f⟩ := exists_blend hz
  exact ⟨⟨B.polar,v,w⟩,⟨rfl,hv₀,hw₀,⟨sub_nonneg.mpr (hr.1.trans hr.2),hx⟩,
    ⟨sub_nonneg.mpr (hz.1.trans hz.2),hy⟩⟩,ep,x,y,h₁,h₂,e,f⟩

end Chart.Series
end
end N18.Interpolation.LabelLaw.Ball
