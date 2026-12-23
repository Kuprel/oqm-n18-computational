import N18.Radial.ChartTinySurvey

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

/-- An affine lower price, in units of the Schur comparison.
Prices are measured at both ends of the interval. -/
structure Pass where
  e : Edge
  a : ℚ
  b : ℚ

namespace Pass
variable (j : Pass)

def mass (i : KeyId) := j.e.mass i
def fee (i : KeyId) := (j.a+j.b)*j.mass i

def row (i : KeyId) : Ledger.Row :=
  ⟨j.e.cap i,j.a,((j.b:ℝ)-j.a)/j.e.width,j.e.width⟩

def check (p : Vector) :=
  let q := max (dot j.e.v p) (dot j.e.w p)
  decide (0 ≤ j.a ∧ j.a ≤ j.b ∧ j.a*q ≤ j.e.low ∧ j.b*q ≤ j.e.high)

theorem row_mass (i : KeyId) : (j.row i).mass (j.row i).L = (j.mass i:ℝ) := by
  simp [row,Ledger.Row.mass,Pass.mass,Edge.mass]

variable {j} {p : Vector} {d : Table → ℝ} (g : j.e.Good d) (h : j.check p = true)
include g

theorem pos : (0:ℝ) < (j.e.width:ℝ) := by
  exact_mod_cast sub_pos.mpr g.width

theorem price_end (i : KeyId) : (j.row i).price (j.row i).L = j.b := by
  rw [Ledger.Row.price,row,div_mul_cancel₀ _ (pos g).ne']
  ring

theorem row_fee (i : KeyId) : (j.row i).fee (j.row i).L = (j.fee i:ℝ) := by
  rw [Ledger.Row.fee,price_end g,j.row_mass,fee,Rat.cast_mul,Rat.cast_add]
  rfl

include h

theorem ordered (i : KeyId) {q : ℚ} (hq : q ≤ j.a) :
    (j.row i).Ordered q := by
  have hv : (j.a:ℝ) ≤ j.b := by exact_mod_cast (of_decide_eq_true h).2.1
  exact ⟨by simp only [row]; exact_mod_cast g.cap i,by simp only [row]; exact_mod_cast hq,
    div_nonneg (sub_nonneg.mpr hv) (pos g).le,(pos g).le⟩

theorem covers (R : Frame) (hR : Interior R) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (he : Hats.height R = line j.e.l j.e.u t) :
    line j.a j.b t * bill mark (flat p) (tag j.e.s j.e.b R) ≤
      d (tag j.e.s j.e.b R) := by
  rw [g.bill_eq R ht he]
  let q := max (dot j.e.v p) (dot j.e.w p)
  obtain ⟨ha,hb,hl,hu⟩ := of_decide_eq_true h
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hw : 0 ≤ line j.a j.b t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (by exact_mod_cast ha))
      (mul_nonneg ht.1.le (by exact_mod_cast ha.trans hb))
  refine le_trans (mul_le_mul_of_nonneg_left (line_bound ht'
    (by exact_mod_cast (le_max_left (dot j.e.v p) (dot j.e.w p)) :
      (dot j.e.v p:ℝ) ≤ q)
    (by exact_mod_cast (le_max_right (dot j.e.v p) (dot j.e.w p)))) hw) ?_
  rw [show line j.a j.b t * q = line ((j.a:ℝ)*q) ((j.b:ℝ)*q) t by unfold line; ring]
  exact (line_le ht' (by exact_mod_cast hl) (by exact_mod_cast hu)).trans (g.cost R hR t ht he)

theorem major (i : Axis) (u : ℝ) (hp : ∀ i, 0 < flat p i) :
    Major j.e.region (reward (flat p) d i u)
      (mean i.2 * (j.row i.1).excess u / 2) := by
  have ho := ordered g h i.1 le_rfl
  have hh : (j.e.l:ℝ) ≤ j.e.u := by exact_mod_cast g.width.le
  rw [Ledger.Row.excess,show (j.row i.1).L = (j.e.u:ℝ)-j.e.l by
    simp [row,Edge.width]]
  apply Major.zonal j.e.s j.e.b i.2 hh ho.zero ho.slope
  rintro x ⟨R,rfl,hR,hr⟩
  obtain ⟨t,ht,he⟩ := interpolate hr
  refine ⟨R,⟨hr.1.le,hr.2.le⟩,rfl,?_⟩
  have hl := reward_le (a := u) hp (g.mark_le R ht he i) (covers g h R hR ht he)
  have heq : u-(j.row i.1).P-(j.row i.1).Q*(Hats.height R-j.e.l) = u-line j.a j.b t := by
    have hw : Hats.height R-j.e.l = (j.e.width:ℝ)*t := by
      rw [he,Edge.width,Rat.cast_sub]
      unfold line; ring
    rw [hw,row,← mul_assoc,div_mul_cancel₀ _ (pos g).ne']
    unfold line; ring
  rw [heq]
  exact hl

end Pass
end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
