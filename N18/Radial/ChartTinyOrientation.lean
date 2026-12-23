import N18.Radial.ChartTinyZoneBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

variable {j : Pass} {S : Strip} {p : Vector} {d : Table → ℝ} (g : Good S d j.e) (h : j.check p = true)
include g

theorem pos : (0:ℝ) < (j.e.width:ℝ) := by
  exact_mod_cast sub_pos.mpr g.width

theorem price_end (i : KeyId) : (j.row i).price (j.row i).L = j.b := by
  rw [Ledger.Row.price,Pass.row,div_mul_cancel₀ _ (pos g).ne']
  ring

theorem row_fee (i : KeyId) : (j.row i).fee (j.row i).L = (j.fee i:ℝ) := by
  rw [Ledger.Row.fee,price_end g,j.row_mass,Pass.fee,Rat.cast_mul,Rat.cast_add]
  rfl

include h

theorem ordered (i : KeyId) {q : ℚ} (hq : q ≤ j.a) :
    (j.row i).Ordered q := by
  have hv : (j.a:ℝ) ≤ j.b := by exact_mod_cast (of_decide_eq_true h).2.1
  exact ⟨by simp only [Pass.row]; exact_mod_cast g.cap i,by simp only [Pass.row]; exact_mod_cast hq,
    div_nonneg (sub_nonneg.mpr hv) (pos g).le,(pos g).le⟩

theorem covers (hp : ∀ i, 0 < Pole.flat p i) (R : Frame) (hR : Interior R) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (he : S.y R = line j.e.l j.e.u t) :
    line j.a j.b t * bill mark (Pole.flat p) (tag j.e.s j.e.b R) ≤
      d (tag j.e.s j.e.b R) := by
  obtain ⟨α,hα,hp',hd'⟩ := g.price p (fun i => (hp i).le) R hR t ht he
  apply le_of_mul_le_mul_left _ hα
  rw [mul_left_comm]

  let q := max (Pole.dot j.e.v p) (Pole.dot j.e.w p)
  obtain ⟨ha,hb,hl,hu⟩ := of_decide_eq_true h
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hw : 0 ≤ line j.a j.b t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (by exact_mod_cast ha))
      (mul_nonneg ht.1.le (by exact_mod_cast ha.trans hb))
  refine le_trans (mul_le_mul_of_nonneg_left (hp'.trans (line_bound ht'
    (by exact_mod_cast (le_max_left (Pole.dot j.e.v p) (Pole.dot j.e.w p)) :
      (Pole.dot j.e.v p:ℝ) ≤ q)
    (by exact_mod_cast (le_max_right (Pole.dot j.e.v p) (Pole.dot j.e.w p))))) hw) ?_
  rw [show line j.a j.b t * q = line ((j.a:ℝ)*q) ((j.b:ℝ)*q) t by unfold line; ring]
  exact (line_le ht' (by exact_mod_cast hl) (by exact_mod_cast hu)).trans hd'

theorem major (i : Axis) (u : ℝ) (hp : ∀ i, 0 < Pole.flat p i) :
    Major (region S j.e) (bonus p d i u)
      (mean i.2 * (j.row i.1).excess u / 2) := by
  have ho := ordered g h i.1 le_rfl
  have hh : (j.e.l:ℝ) ≤ j.e.u := by exact_mod_cast g.width.le
  rw [Ledger.Row.excess,show (j.row i.1).L = (j.e.u:ℝ)-j.e.l by
    simp [Pass.row,Edge.width]]
  obtain ⟨H,δ,hn,hd,hm,l⟩ := g.shade i
  apply lifted j.e.s j.e.b S g.cover i hh hn ho.slope hd hm
  rintro x ⟨R,rfl,hR,hr⟩
  obtain ⟨t,ht,he⟩ := interpolate hr
  refine ⟨R,⟨⟨hr.1.le,hr.2.le⟩,by rw [g.cover.1,g.cover.2]; exact (rect_range _ _).2⟩,
    rfl,?_⟩
  have hl := bonus_le (a := u) hp (l R hR hr) (covers g h hp R hR ht he)
  have heq : u-(j.row i.1).P-(j.row i.1).Q*(S.y R-j.e.l) = u-line j.a j.b t := by
    have hw : S.y R-j.e.l = (j.e.width:ℝ)*t := by
      rw [he,Edge.width,Rat.cast_sub]
      unfold line; ring
    rw [hw,Pass.row,← mul_assoc,div_mul_cancel₀ _ (pos g).ne']
    unfold line; ring
  rw [heq]
  exact hl


end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
