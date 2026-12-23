import N18.Radial.ChartTinyLifted
import N18.Radial.ChartTinyPaired

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

def region (S : Strip) (e : Edge) := {x | ∃ R, x = tag e.s e.b R ∧
  Interior R ∧ S.y R ∈ Ioo (e.l:ℝ) e.u}

/-- A tilted band may use any upper profile with the indicated angular error.
The same positive scale multiplies the cost and the pointwise exposure. -/
structure Good (S : Strip) (d : Table → ℝ) (e : Edge) : Prop where
  width : e.l < e.u
  cap : ∀ i, 0 ≤ e.cap i
  cover : complete S
  shade : ∀ i : Axis, ∃ H δ : ℝ, 0 ≤ H ∧ 0 ≤ δ ∧
    S.weight * (1+8*δ)*H ≤ e.cap i.1 ∧
    ∀ R, Interior R → S.y R ∈ Ioo (e.l:ℝ) e.u →
      mid i (tag e.s e.b R) ≤ H*(wave i (S.angle R)+δ)
  price : ∀ p : Vector, (∀ i, 0 ≤ Pole.flat p i) →
    ∀ R, Interior R → ∀ t ∈ Ioo (0:ℝ) 1, S.y R = line e.l e.u t →
    ∃ α : ℝ, 0 < α ∧
      α * bill mark (Pole.flat p) (tag e.s e.b R) ≤ line (Pole.dot e.v p) (Pole.dot e.w p) t ∧
      line e.low e.high t ≤ α * d (tag e.s e.b R)

namespace Good
variable {S : Strip} {d : Table → ℝ} {e : Edge} (g : Good S d e)
include g

theorem major (i : Axis) :
    Major (region S e) (mid i) (mean i.2 * (e.mass i.1:ℝ)) := by
  obtain ⟨H,δ,hn,hd,hm,h⟩ := g.shade i
  have hl : (e.l:ℝ) ≤ e.u := by exact_mod_cast g.width.le
  apply Major.widen (u := mean i.2 * ((e.cap i.1:ℝ)*gain 1 0 (e.u-e.l))/2)
  · refine lifted e.s e.b S g.cover i hl hn le_rfl hd hm ?_
    rintro x ⟨R,rfl,hR,hr⟩
    exact ⟨R,⟨⟨hr.1.le,hr.2.le⟩,by rw [g.cover.1,g.cover.2]; exact (rect_range _ _).2⟩,
      rfl,by simpa using h R hR hr⟩
  simp [Edge.mass,Edge.width,gain]
  apply le_of_eq
  ring

theorem absent (i : Axis) (hi : e.cap i.1 ≤ 0) {x : Table} (hx : x ∈ region S e) :
    mid i x = 0 := by
  obtain ⟨H,δ,hn,hd,hm,h⟩ := g.shade i
  have hw : 0 < S.weight := by rw [Strip.weight,g.cover.1,g.cover.2,sub_zero]; exact one_div_pos.mpr S.pos
  have hM : S.weight * (1+8*δ) * H ≤ 0 := hm.trans (by exact_mod_cast hi)
  have h0 := le_antisymm (nonpos_of_mul_nonpos_right hM (by positivity)) hn
  obtain ⟨R,rfl,hR,hr⟩ := hx
  exact le_antisymm ((h R hR hr).trans_eq (by rw [h0,zero_mul])) (mid_nn _ _)

theorem cut (p : Vector) (hp : ∀ i, 0 ≤ Pole.flat p i) {x : Table} (hx : x ∈ region S e)
    (hd : d x ≤ bill mark (Pole.flat p) x) : (!e.drop p) = true := by
  obtain ⟨R,rfl,hR,hr⟩ := hx
  obtain ⟨t,ht,he⟩ := interpolate hr
  obtain ⟨α,hα,hp',hd'⟩ := g.price p hp R hR t ht he
  suffices v : e.drop p = false by simp [v]
  apply Bool.eq_false_iff.mpr
  intro y
  obtain ⟨a,b,c⟩ := of_decide_eq_true y
  exact (line_lt ht (by exact_mod_cast a : (Pole.dot e.v p:ℝ) ≤ e.low)
    (by exact_mod_cast b : (Pole.dot e.w p:ℝ) ≤ e.high) (by exact_mod_cast c)).not_ge
    (hd'.trans ((mul_le_mul_of_nonneg_left hd hα.le).trans hp'))

end Good

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
