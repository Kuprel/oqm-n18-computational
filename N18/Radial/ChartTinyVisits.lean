import N18.Radial.ChartTinyWindows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


def unit : Vector := fun _ => 1
theorem unit_pos (i : Axis) : 0 < Pole.flat unit i := by simp [Pole.flat,unit]

theorem unit_cost (s b : Bool) {R : Frame} (hR : Interior R) :
    bill mark (Pole.flat unit) (tag s b R) = 1 := by
  simpa [bill,Pole.flat,unit] using Cap.mark_one s b hR

variable {S : Strip} {d : Table → ℝ} {j : Pass} {js : List Pass} {c r : ℚ}

theorem surplus (g : Holds S d j.e) (h : allows j) (i : Axis) (a : ℝ) :
    Major (Cap.region S j.e) (Cap.bonus unit d i a) (mean i.2*(j.row i.1).excess a/2) := by
  have ho := entry g h i.1 le_rfl
  obtain ⟨v,g⟩ := g
  have u : (0:ℝ) < j.e.width := by exact_mod_cast sub_pos.mpr g.width
  rw [Ledger.Row.excess,show (j.row i.1).L = (j.e.u:ℝ)-j.e.l by simp [Pass.row,Edge.width]]
  apply g.major i _ ho.slope
  intro R hR hy
  obtain ⟨t,ht,he⟩ := interpolate hy
  have hp : line j.a j.b t * bill mark (Pole.flat unit) (tag j.e.s j.e.b R) ≤
      d (tag j.e.s j.e.b R) := by
    rw [unit_cost _ _ hR,mul_one]
    exact (line_le ⟨ht.1.le,ht.2.le⟩ (by exact_mod_cast h.2.2.1) (by exact_mod_cast h.2.2.2)).trans
      (g.price R hR t ht he)
  have heq : a-(j.row i.1).P-(j.row i.1).Q*(S.y R-j.e.l) = a-line j.a j.b t := by
    have hw : S.y R-j.e.l = (j.e.width:ℝ)*t := by
      rw [he,Edge.width,Rat.cast_sub]
      unfold line; ring
    rw [hw,Pass.row,← mul_assoc,div_mul_cancel₀ _ u.ne']
    unfold line; ring
  rw [heq]
  exact Cap.bonus_le unit_pos le_rfl hp

def Allows (D : Set Table) (d : Table → ℝ) (i : Axis) (a c r : ℝ) :=
  ∃ z ≤ a, Major D (Cap.bonus unit d i z) (r*a^2/2 - (a-z)*c)

theorem permits (k : Axis) (a : ℝ) (hr : 0 < r) (hrun : run 0 js = true)
    (h : inspect k.1 c r 0 0 js = true) (g : ∀ j ∈ js, Holds S d j.e) :
    Allows (Cap.group S js) d k a (mean k.2*c) (mean k.2*r) := by
  obtain ⟨o,m⟩ := run_ok k.1 hrun g
  have l := inspect_ok _ h o g
  obtain ⟨z,hz,hv⟩ := l.support (by exact_mod_cast hr) a
  have hm := Major.list (A := Cap.group S js) (S := fun j : Pass => Cap.region S j.e)
    (c := fun j => mean k.2 * (j.row k.1).excess z / 2) js
    (fun j hj => surplus (g _ hj) (m _ hj) k z) (fun _ hx => hx)
  refine ⟨z,hz.2,hm.widen ?_⟩
  have f : (js.map (fun j => mean k.2 * (j.row k.1).excess z / 2)).sum =
      mean k.2 * Ledger.value (js.map fun j => j.row k.1) z / 2 := by
    simp only [Ledger.value,List.map_map,Function.comp_def]
    clear h hrun g o m l hv hm
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,ih,mul_add,add_div]
  rw [f]
  simp only [Rat.cast_zero] at hv
  linarith only [mul_le_mul_of_nonneg_left hv (mean_pos k.2).le]

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
