import N18.Majority.Alignment

/-! # The longitude certificate implies both rounding bounds -/
noncomputable section
namespace N18.Majority.Compass
open Real Five Quadrature
open Fence (dil)
open Harmonic (U Ray u_pos)
open Harmonic.Angle (B cosine b_pos cosine_gap get_index X_div Y_div)

variable {m : ℕ} {rs : List Ray} {i : ℕ}

theorem close_one : |(1:ℝ)-dec B| ≤ 5/B := by
  norm_num [dec,B]

theorem close_cos (hm : 500 ≤ m) (hi : i ≤ 8*m) :
    |cos (i*step m)-dec (cosine m i)| ≤ 5/B :=
  cosine_gap (by omega) hi

theorem strong_x (hm : 500 ≤ m) : 5/2 ≤ dil*(2*cos (2*step m)+1)*1 := by
  unfold dil
  linarith only [factor_low hm]

theorem strong_y (hm : 500 ≤ m) : 5/2 ≤ dil*(2*cos (2*step m)+1)*cos (2*step m) := by
  have t := factor_low hm
  have e := mul_le_mul (show (299998:ℝ)/100000 ≤ 2*cos (2*step m)+1 by linarith only [t])
    t (by norm_num) (by linarith only [t])
  unfold dil
  linarith only [e]

theorem high_x (hm : 500 ≤ m) :
    3*cos (step m)*(r₁ (step m)*dil) = dil*(2*cos (2*step m)+1)*1 := by
  have := ca_pos (range_good hm)
  unfold r₁
  field_simp

theorem high_y (m : ℕ) :
    3*1*(r₂ (step m)*dil) = dil*(2*cos (2*step m)+1)*cos (2*step m) := by
  unfold r₂
  ring

structure Checked (m i : ℕ) (r : Ray) : Prop where
  valid : r.Valid
  dx : |X (step m) (node m i)-r.X| ≤ 1/U
  dy : |Y (step m) (node m i)-r.Y| ≤ 1/U

theorem shape (h : aligned m rs = true) : 500 ≤ m ∧ m ≤ 4096 ∧ rs.length = 2*m :=
  of_decide_eq_true ((Bool.and_eq_true ..).mp h).1

theorem checked (h : aligned m rs = true) (hi : i < rs.length) :
    Checked m i (rs.getD i default) := by
  obtain ⟨hm,_,hl⟩ := shape h
  let r := rs.getD i default
  have hw := List.all_eq_true.mp ((Bool.and_eq_true ..).mp h).2 _ (get_index hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  have hv : r.Valid := hw.1.1
  have hc := close_cos (i:=1) hm (by omega)
  have hd := close_cos (i:=2) hm (by omega)
  push_cast at hc hd
  rw [one_mul] at hc
  have hx := difference_ok hw.1.2
  have hy := difference_ok hw.2
  rw [X_div] at hx
  rw [Y_div] at hy
  have e := close_cos (i:=2*i+1) hm (by omega)
  have f := close_cos (i:=2*(2*i+1)) hm (by omega)
  push_cast at e f
  have p := transfer_gap (Harmonic.Ray.bounds hv).1 (abs_cos_le_one _) (abs_cos_le_one _)
    (abs_cos_le_one _) (by norm_num : |(1:ℝ)| ≤ 1) e hc hd close_one hx
  have q := transfer_gap (Harmonic.Ray.bounds hv).2 (abs_cos_le_one _) (by norm_num : |(1:ℝ)| ≤ 1)
    (abs_cos_le_one _) (abs_cos_le_one _) f close_one hd hd hy
  rw [mul_assoc (2:ℝ) (2*i+1)] at q
  exact ⟨hv,division_ok p (high_x hm) (zero_lt_one.trans_le (factor_bounds hm).1.1) (strong_x hm),
    division_ok q (high_y m) (zero_lt_one.trans_le (factor_bounds hm).1.2) (strong_y hm)⟩

theorem pick_safe {r : Ray} (hm : 500 ≤ m) (hc : Checked m i r)
    {c : ℕ} (hc' : c ≤ 12*Harmonic.H) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Pick.Ok ⟨⟨mkNode r,c⟩,X (step m) (node m i),Y (step m) (node m i),a⟩ :=
  ⟨ha,ha',hc',rfl,hc.valid,X_le hm _,Y_le hm _,hc.dx,hc.dy⟩

#print axioms checked
end N18.Majority.Compass
