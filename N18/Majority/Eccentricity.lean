import N18.Majority.Incline

/-! # Controlling the transverse bias -/
noncomputable section
namespace N18.Majority
open Harmonic (Mix M U Between Law prob u_pos m_pos)

variable {b : Budget} {m n v : Model} {s c s' : ℝ}

theorem transverse_error {i : ℕ} (h : transverse m i = true) :
    |m.arc.C^2 + ((i:ℝ)/U)^2-1| ≤ 8/(M:ℝ) := by
  simp only [transverse,decide_eq_true_eq] at h
  have a := Nat.cast_le (α:=ℝ) |>.mpr h.1
  have d := Nat.cast_le (α:=ℝ) |>.mpr h.2
  push_cast at a d
  have hu := u_pos
  have hm := m_pos
  change |((m.bias:ℝ)/M)^2 + ((i:ℝ)/U)^2-1| ≤ 8/(M:ℝ)
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [a,d]

structure Accurate (m : Model) : Prop where
  law : m.arc.check false = true
  sane : m.Sane
  c0 : 0 ≤ m.arc.C
  c1 : m.arc.C ≤ 14/100
  low : 98/100 ≤ m.arc.lower
  high : m.arc.upper ≤ 1
  error : ∀ {y}, y=m.arc.lower ∨ y=m.arc.upper → |m.arc.C^2+y^2-1| ≤ 8/(M:ℝ)

theorem Model.accuracy (h : precision m = true) : Accurate m := by
  simp only [precision,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,w,x,y,z⟩,d⟩,e⟩ := h
  refine ⟨a,⟨w.trans (by decide),y,z⟩,prob_nonneg _,?_,?_,
    (div_le_one u_pos).mpr (Nat.cast_le.mpr z),?_⟩
  · change (m.bias:ℝ)/M ≤ 14/100
    exact (div_le_iff₀ m_pos).mpr ((Nat.cast_le.mpr w).trans (by norm_num [M]))
  · change 98/100 ≤ (m.lower:ℝ)/U
    exact (le_div_iff₀ u_pos).mpr (le_trans (by norm_num [U]) (Nat.cast_le.mpr x))
  · rintro _ (rfl|rfl)
    · exact transverse_error d
    · exact transverse_error e

theorem Accurate.range (h : Accurate m) (e : s'=m.arc.lower ∨ s'=m.arc.upper) :
    98/100 ≤ s' ∧ s' ≤ 1 := by
  have ho := Law.ordered h.law
  rcases e with rfl|rfl
  · exact ⟨h.low,ho.trans h.high⟩
  · exact ⟨h.low.trans ho,h.high⟩

theorem c_bounds (hm : Accurate m) (hn : Accurate n) (k : Between m.arc n.arc c s) :
    (0 ≤ c ∧ c ≤ 14/100) ∧ (98/100 ≤ s ∧ s ≤ 1) := by
  constructor
  · rw [← k.c_eq]
    exact ⟨k.u.lower hm.c0 hn.c0,k.u.upper hm.c1 hn.c1⟩
  · rw [← k.s_eq]
    exact ⟨k.u.lower (hm.low.trans k.left.1) (hn.low.trans k.right.1),
      k.u.upper (k.left.2.trans hm.high) (k.right.2.trans hn.high)⟩

theorem bias_span (h : adjoining b m n = true) (k : Between m.arc n.arc c s)
    (hv : v=m ∨ v=n) : |v.arc.C-c| ≤ prob b.bias := by
  simp only [adjoining,Harmonic.biasPair,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl : m.arc.C ≤ n.arc.C :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1.1.1.le) m_pos.le
  have hu : n.arc.C ≤ m.arc.C+prob b.bias := by
    change (n.bias:ℝ)/M ≤ (m.bias:ℝ)/M + (b.bias:ℝ)/M
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2) m_pos.le
  rw [← k.c_eq]
  have h₀ := k.u.lower le_rfl hl
  have h₁ := k.u.upper hl le_rfl
  rcases hv with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [hl,hu,h₀,h₁]

theorem transverse_span (hv : Accurate v) (hc : 0 ≤ c ∧ c ≤ 14/100)
    (hs : 98/100 ≤ s) (he : c^2+s^2=1)
    (hw : |v.arc.C-c| ≤ prob b.bias) (h : s'=v.arc.lower ∨ s'=v.arc.upper) :
    |s'-s| ≤ 15/100*prob b.bias + 5/M := by
  have h0 := prob_nonneg b.bias
  have ha := hv.range h
  have hb : |v.arc.C^2-c^2| ≤ 28/100*prob b.bias := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul (by rw [abs_le];constructor <;>
      linarith only [hv.c0,hv.c1,hc.1,hc.2]) hw (abs_nonneg _) (by norm_num)
  have hd : |s'+s| * |s'-s| ≤ 8/(M:ℝ) + 28/100*prob b.bias := by
    rw [← abs_mul,← sq_sub_sq]
    have hf := abs_le.mp (hv.error h)
    have hg := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith only [he,hf.1,hf.2,hg.1,hg.2]
  have hg : 196/100 ≤ |s'+s| :=
    le_trans (by linarith only [ha.1,hs]) (le_abs_self _)
  have hz := (mul_le_mul_of_nonneg_right hg (abs_nonneg (s'-s))).trans hd
  norm_num [M] at hz ⊢
  linarith only [hz,h0]

#print axioms transverse_span
end N18.Majority
