import N18.Majority.CoverProof

/-!
# Coordinates of a physical setting inside the checked boxes

The auxiliary law below has its entire mass in the reserve. Only the
bias and its two transverse bounds are used by the chord and tangent
lemmas shared with the harmonic construction.
-/
namespace N18.Majority
open Harmonic (M U H Mix Dir Through Between Law coord u_pos m_pos h_pos)

def Model.arc (m : Model) : Law :=
  ⟨m.bias,M,m.lower,m.upper,10000,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩

noncomputable section
namespace Fence
open Harmonic.Shield

def param (u : Mix) := 64*u.b
theorem param_nn (u : Mix) : 0 ≤ param u := mul_nonneg (by norm_num) u.right
theorem param_le (u : Mix) : param u ≤ 64 := by
  unfold param
  linarith only [u.left,u.unit]

theorem param_eq (u : Mix) (x y : ℝ) :
    blend (param u) x y = 64*u.avg x y := by
  unfold blend param Mix.avg
  linear_combination -64*x*u.unit

theorem scale_param (u : Mix) (x y : ℝ) {d r : ℝ} (hd : 0 < d)
    (he : u.avg (x/d) (y/d) = r) :
    blend (param u) x y = 64*d*r := by
  rw [param_eq,← he]
  unfold Mix.avg
  field_simp

variable {a b : Model} {xs : List Dir} {c s t h : ℝ}

theorem coord_box (k : Between a.arc b.arc c s) (d : Through xs t h)
    (hab : a.bias ≤ b.bias) (hdir : d.p.next d.q = true)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t^2+h^2=1) :
    Covers (setup a b d.p d.q) c s t h (param k.u) (param d.u) := by
  have hc : 0 ≤ c := by
    rw [← k.c_eq]
    exact k.u.lower (Harmonic.prob_nn _) (Harmonic.prob_nn _)
  have eqC := scale_param k.u (a.bias:ℝ) b.bias m_pos (r:=c) k.c_eq
  have eqT := scale_param d.u d.p.x d.q.x u_pos (r:=d.r*t) d.t_eq
  have eqH := scale_param d.u d.p.y d.q.y u_pos (r:=d.r*h) d.h_eq
  simp only [Dir.next,Bool.and_eq_true,decide_eq_true_eq] at hdir
  have hl : (U:ℝ) ≤ d.r*U := le_mul_of_one_le_left u_pos.le d.ge
  have hr := norm_both d he
  have hv : 0 < max (normUp d.p) (normUp d.q) :=
    lt_of_lt_of_le (Nat.succ_pos _) (le_max_left ..)
  unfold setup
  refine ⟨hab,hc,eqC,?_,?_,ht,hh,hdir.1.1,hdir.1.2.1,hv,?_,?_,?_,?_⟩
  · rw [← div_le_iff₀' u_pos,← k.s_eq]
    apply k.u.lower
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) u_pos.le).trans k.left.1
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..)) u_pos.le).trans k.right.1
  · rw [← le_div_iff₀' u_pos,← k.s_eq]
    apply k.u.upper
    · exact k.left.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..)) u_pos.le)
    · exact k.right.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) u_pos.le)
  · dsimp only
    linarith only [eqT,mul_le_mul_of_nonneg_right hl ht]
  · dsimp only
    linarith only [eqT,mul_le_mul_of_nonneg_right hr ht]
  · dsimp only
    linarith only [eqH,mul_le_mul_of_nonneg_right hl hh]
  · dsimp only
    linarith only [eqH,mul_le_mul_of_nonneg_right hr hh]

def price (j : Seg) (w : Quote) (z x : ℝ) :=
  column j w z x / (((R j:ℝ)-L j)*H)

def Field.price (f : Field) (j : Seg) (m n : Mix) (z x : ℝ) :=
  m.avg (n.avg (Fence.price j f.la z x) (Fence.price j f.lb z x))
    (n.avg (Fence.price j f.ra z x) (Fence.price j f.rb z x))

theorem Field.raw_price (f : Field) (j : Seg) (m n : Mix) (z x : ℝ) :
    f.raw j z (param m) (param n) x = factor j * (H * f.price j m n z x) := by
  simp only [Field.raw,param_eq,Field.price,Fence.price,factor,Mix.avg]
  have hz := sub_pos.mpr (Nat.cast_lt (α:=ℝ) |>.mpr (seg_strict j))
  have := h_pos
  field_simp

theorem protects_ok {g : Spec} {v w : String}
    (k : Between a.arc b.arc c s) (d : Through (Harmonic.extended g.tilts) t h)
    (hab : a.bias ≤ b.bias) (hdir : d.p.next d.q = true)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t^2+h^2=1)
    (hg : protects a b g v w = true)
    {z y x : ℝ} {j : Seg} (hl : coord (L j) ≤ z) (hr : z ≤ coord (R j))
    (hy : 0 ≤ y) (hy' : z^2+y^2=1) (hx : |x| ≤ 1) :
    (surface v.toUTF8 w.toUTF8 d.p d.q).price j k.u d.u z x ≤
      Harmonic.quoteAt false (c*z) (t*z+s*h*y*x) := by
  have f := coord_box k d hab hdir ht hh he
  have hw := d.pair.test hg
  unfold panel at hw
  have hp := List.all_eq_true.mp hw j (List.mem_finRange _)
  have hb := cover_ok (d:=⟨L j,R j,0,64,0,64⟩) f hx hy hy' (seg_strict j) (seg_top j)
    hl hr (by simpa using param_nn k.u) (by simpa using param_le k.u)
    (by simpa using param_nn d.u) (by simpa using param_le d.u) hp
  rw [Field.raw_price] at hb
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hb (factor_pos j)) h_pos

#print axioms protects_ok
end Fence
end
end N18.Majority
