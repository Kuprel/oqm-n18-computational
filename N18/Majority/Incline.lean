import N18.Majority.Separation

/-! # A physical tilt and its signed grid neighbours -/
noncomputable section
namespace N18.Majority
open Harmonic (Mix M U Dir Through prob u_pos m_pos walk)

theorem cov_bound {a b c d x y : ℝ} (h : a^2+b^2 ≤ x^2) (k : c^2+d^2 ≤ y^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |a*c+b*d| ≤ x*y := by
  refine unit_sq ?_ (mul_nonneg hx hy)
  rw [mul_pow]
  have e := mul_le_mul h k (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  linarith only [e,sq_nonneg (a*d-b*c)]

theorem triangle_sq {a b c d x y : ℝ} (h : a^2+b^2 ≤ x^2) (k : c^2+d^2 ≤ y^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (a+c)^2+(b+d)^2 ≤ (x+y)^2 := by
  linarith only [h,k,(le_abs_self _).trans (cov_bound h k hx hy)]

theorem prob_nonneg (n : ℕ) : 0 ≤ prob n := by unfold prob;positivity

variable {p q r : Dir} {b : Budget}

theorem inclined (h : inclination p = true) : Bounded p.pt ∧
    p.T^2+p.B^2 ≤ (1+2/M)^2 := by
  simp only [inclination,decide_eq_true_eq] at h
  obtain ⟨a,b,c⟩ := h
  have k := Int.cast_le (R:=ℝ) |>.mpr c
  push_cast at k
  refine ⟨⟨a,b⟩,?_⟩
  have hu := u_pos
  have hm := m_pos
  unfold Dir.T Dir.B
  field_simp
  linarith only [k]

theorem tilt_dist (h : tight b p q = true) :
    (q.T-p.T)^2+(q.B-p.B)^2 ≤ (prob b.tilt)^2 := by
  have k := Int.cast_le (R:=ℝ) |>.mpr (of_decide_eq_true h)
  push_cast at k
  have hu := u_pos
  have hm := m_pos
  unfold Dir.T Dir.B prob
  field_simp
  linarith only [k]

theorem tilt_avg (h : tight b p q = true) (e : r = p ∨ r = q) (u : Mix) :
    (r.T-u.avg p.T q.T)^2+(r.B-u.avg p.B q.B)^2 ≤ (prob b.tilt)^2 := by
  rw [← u.same r.T,← u.same r.B,← u.sub,← u.sub]
  have k := tilt_dist h
  have j : (p.T-q.T)^2+(p.B-q.B)^2 ≤ (prob b.tilt)^2 := by
    rw [sub_sq_comm p.T,sub_sq_comm p.B]
    exact k
  rcases e with rfl|rfl
  · exact u.disk (by simp [sq_nonneg]) j
  · exact u.disk k (by simp [sq_nonneg])

variable {t v : ℝ} {xs : List Dir}

theorem tilt_support (d : Through xs t v) (he : t^2+v^2=1)
    (hw : walk (tight b) xs = true) (hi : xs.all inclination = true)
    (e : r = d.p ∨ r = d.q) :
    (r.T-t)^2+(r.B-v)^2 ≤ (prob b.tilt+2/M)^2 := by
  have h := d.u.disk (inclined (List.all_eq_true.mp hi _ d.pair.mem.1)).2
    (inclined (List.all_eq_true.mp hi _ d.pair.mem.2)).2
  rw [d.t_eq,d.h_eq,mul_pow,mul_pow,← mul_add,he,mul_one] at h
  have hd : d.r-1 ≤ 2/(M:ℝ) := by
    have hl := le_trans (le_abs_self _) (unit_sq h (by positivity))
    linarith only [hl]
  have hu : (d.u.avg d.p.T d.q.T-t)^2 + (d.u.avg d.p.B d.q.B-v)^2 ≤ (2/(M:ℝ))^2 := by
    rw [d.t_eq,d.h_eq]
    calc
      _ = (d.r-1)^2*(t^2+v^2) := by ring
      _ ≤ _ := by rw [he,mul_one]; exact pow_le_pow_left₀ (sub_nonneg.mpr d.ge) hd _
  simpa only [sub_add_sub_cancel] using
    triangle_sq (tilt_avg (d.pair.test hw) e d.u) hu (prob_nonneg _) (by positivity)

#print axioms tilt_support
end N18.Majority
