import N18.Majority.Branch

/-! # Error estimates for the two signed branches -/
noncomputable section
namespace N18.Majority
open Harmonic (Beam Ray W H U Mix sg quoteAt h_pos u_pos)

structure Fits (b : Beam) (A C D B : ℝ) : Prop where
  valid : b.Valid
  anchor : (b.a:ℝ) ≤ A ∧ A ≤ (b.a:ℝ)+1
  bias : (b.l:ℝ) ≤ C ∧ C ≤ (b.l:ℝ)+1
  bottom : (b.c:ℝ) ≤ D ∧ D ≤ (b.c:ℝ)+3
  top : (b.b:ℝ) ≤ B ∧ B ≤ (b.b:ℝ)+3
  bound : B ≤ 11/10*H
  order : D ≤ B

variable {b : Beam} {r : Ray} {A C D B x : ℝ}

theorem approx_projection {k : ℕ} {w : ℝ}
    (ha : (b.a:ℝ) ≤ A ∧ A ≤ (b.a:ℝ)+1)
    (hk : (k:ℝ) ≤ w ∧ w ≤ (k:ℝ)+3) (hw : w ≤ 11/10*H)
    (hr : r.Valid) (hx : |x-r.X| ≤ 1/U) :
    |(A+w*x)-((b.a:ℝ)+k*r.X)| ≤ 114 := by
  have hw0 := (Nat.cast_nonneg _).trans hk.1
  have v₁ := mul_le_mul hw hx (abs_nonneg _) (hw0.trans hw)
  have v₂ := mul_le_mul (sub_le_iff_le_add'.mpr hk.2) (Harmonic.Ray.bounds hr).1
    (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg hw0,← abs_mul,Harmonic.h_val,Harmonic.u_val] at v₁
  rw [← abs_of_nonneg (sub_nonneg.mpr hk.1),← abs_mul] at v₂
  have u := abs_le.mp v₁
  have v := abs_le.mp v₂
  rw [abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,ha.1,ha.2]

theorem Fits.compare (f : Fits b A C D B) (hr : r.Valid) (hx : |x-r.X| ≤ 1/U) :
    |(A+B*x)-((b.a:ℝ)+b.b*r.X)| ≤ 114 ∧ |(A+D*x)-((b.a:ℝ)+b.c*r.X)| ≤ 114 :=
  ⟨approx_projection f.anchor f.top f.bound hr hx,
    approx_projection f.anchor f.bottom (f.order.trans f.bound) hr hx⟩

theorem lower_top (hb : b.Valid) (x : ℝ) :
    |(b.a:ℝ)+b.c*x| ≤ b.top x := by
  have last : (b.a:ℝ)+b.c*x ≤ b.top x := le_max_right ..
  have hi : -((b.a:ℝ)+b.b*x) ≤ b.top x := (le_max_right ..).trans (le_max_left ..)
  rw [abs_le]
  refine ⟨?_,last⟩
  rcases le_total x 0 with h|h
  · have he := mul_le_mul_of_nonpos_right (Nat.cast_le (α:=ℝ) |>.mpr hb.2.2.1) h
    linarith only [hi,he]
  · have he : 0 ≤ (b.a:ℝ)+b.c*x := by positivity
    linarith only [he,last]

theorem Fits.cost (f : Fits b A C D B) (hr : r.Valid) (hx : |x-r.X| ≤ 1/U)
    {w : ℝ} (hl : D ≤ w) (hu : w ≤ B) :
    |A+w*x|-C ≤ ((reply b r).cost.toNat:ℝ) := by
  have ht : |(b.a:ℝ)+b.b*r.X| ≤ b.top r.X := by
    rw [abs_le']
    exact ⟨(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..)⟩
  have ⟨h₁,h₂⟩ := f.compare hr hx
  have k := lower_reply f.valid hr
  have lo := abs_sub_abs_le_abs_sub (A+D*x) ((b.a:ℝ)+b.c*r.X)
  have hi := abs_sub_abs_le_abs_sub (A+B*x) ((b.a:ℝ)+b.b*r.X)
  obtain ⟨m,rfl⟩ := Mix.get hl hu
  have h : |A+m.avg D B*x| ≤ b.top r.X + 114 := by
    have he := m.abs_le (A+D*x) (A+B*x)
    rw [m.add,m.same,m.mul] at he
    exact he.trans (m.upper (by linarith only [lo,h₂,lower_top f.valid r.X])
      (by linarith only [hi,h₁,ht]))
  linarith only [h,k,f.bias.1]

theorem oriented_bound {p q t : ℝ} (s : Bool)
    (hp : |p-q| ≤ 114) (ht : t ≤ oriented s q+1) : t ≤ oriented s p+115 := by
  cases s <;> simp only [oriented,Bool.false_eq_true,↓reduceIte] at ht ⊢ <;>
    linarith only [ht,(abs_le.mp hp).1,(abs_le.mp hp).2]

theorem Fits.sign (f : Fits b A C D B) (hr : r.Valid) (hx : |x-r.X| ≤ 1/U)
    (hh : 128 < (reply b r).cost.toNat) :
    let a := reply b r
    (a.cost.toNat:ℝ) ≤ oriented a.plus (A+B*x)-C+244 ∨
    (a.cost.toNat:ℝ) ≤ oriented a.plus (A+D*x)-C+244 := by
  dsimp only
  obtain ⟨h,h'⟩ := upper_reply f.valid hr hh
  obtain ⟨e,e'⟩ := f.compare hr hx
  rcases chosen f.valid hr h with u|u
  · left
    linarith only [oriented_bound _ e u,h',f.bias.2]
  · right
    linarith only [oriented_bound _ e' u,h',f.bias.2]

#print axioms Fits.sign
end N18.Majority
