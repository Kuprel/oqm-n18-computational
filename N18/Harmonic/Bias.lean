import N18.Harmonic.Blend

/-!
# Enclosing the transverse bias between a chord and a tangent
-/
noncomputable section
namespace N18.Harmonic

def Law.C (l : Law) := prob l.c
def Law.lower (l : Law) := (l.sl:ℝ)/U
def Law.upper (l : Law) := (l.sh:ℝ)/U

variable {l r : Law} {m : Bool}

theorem Law.low_inside (h : Law.check m l = true) : l.C^2 + l.lower^2 ≤ 1 := by
  simp only [Law.check,decide_eq_true_eq,Bool.and_eq_true] at h
  have he : ((l.sl:ℝ)*M)^2+((l.c:ℝ)*U)^2 ≤ ((U:ℝ)*M)^2 := by exact_mod_cast h.1.2.2.2.2.1
  have hu := u_pos
  have hm : (0:ℝ) < M := by norm_num [M]
  unfold Law.C prob Law.lower
  field_simp
  linarith only [he]

theorem Law.ordered (h : Law.check m l = true) : l.lower ≤ l.upper := by
  simp only [Law.check,decide_eq_true_eq,Bool.and_eq_true] at h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1.2.1) u_pos.le

theorem tangent_above {n : ℕ} (h : tangent n l = true) (z : ℝ)
    (hz : z = (n:ℝ)/(2*M)) (hz' : z^2 ≤ 1) :
    1 - l.C * z ≤ l.upper * Real.sqrt (1-z^2) := by
  simp only [tangent,decide_eq_true_eq,ge_iff_le] at h
  have ht := Int.cast_le (R:=ℝ) |>.mpr h
  push_cast at ht
  have hm : (0:ℝ) < M := by norm_num [M]
  have hu := u_pos
  have he : (1-l.C*z)^2 ≤ (l.upper*Real.sqrt (1-z^2))^2 := by
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hz')]
    unfold Law.upper Law.C prob
    rw [hz]
    field_simp
    linarith only [ht]
  have hn : 0 ≤ l.upper * Real.sqrt (1-z^2) := by unfold Law.upper;positivity
  nlinarith only [he,hn]

structure Between (l r : Law) (c s : ℝ) where
  u : Mix
  c_eq : u.avg l.C r.C = c
  s0 : ℝ
  s1 : ℝ
  left : l.lower ≤ s0 ∧ s0 ≤ l.upper
  right : r.lower ≤ s1 ∧ s1 ≤ r.upper
  s_eq : u.avg s0 s1 = s

variable {c s : ℝ}
theorem between_laws (hl : Law.check m l = true) (hr : Law.check m r = true)
    (hp : biasPair l r = true) (hc : l.C ≤ c) (hc' : c ≤ r.C)
    (hs : 0 ≤ s) (he : c^2+s^2=1) :
    Nonempty (Between l r c s) := by
  simp only [biasPair,decide_eq_true_eq,Bool.and_eq_true] at hp
  obtain ⟨u,eu⟩ := Mix.get hc hc'
  have hl' := Law.low_inside hl
  have hr' := Law.low_inside hr
  have hlow := u.disk hl' hr'
  rw [eu] at hlow
  have lo : u.avg l.lower r.lower ≤ s := by nlinarith only [hlow,hs,he]
  let z := (((l.c+r.c:ℕ):ℝ)/(2*M))
  have hz : z = (l.C+r.C)/2 := by
    unfold z Law.C prob
    rw [Nat.cast_add]
    ring
  have hn : z^2 ≤ 1 := by
    rw [hz]
    nlinarith only [hl',hr',sq_nonneg l.lower,sq_nonneg r.lower,sq_nonneg (l.C-r.C)]
  have hn' : z^2 < 1 := by
    have cs : l.C < r.C :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hp.1.1) (by norm_num [M])
    rw [hz]
    nlinarith only [hl',hr',sq_nonneg l.lower,sq_nonneg r.lower,sq_pos_of_pos (sub_pos.mpr cs)]
  have high := u.mono (tangent_above hp.1.2 z rfl hn) (tangent_above hp.2 z rfl hn)
  rw [u.sub,u.same,u.mul,eu,u.mul] at high
  let y := Real.sqrt (1-z^2)
  have hy : 0 < y := Real.sqrt_pos.mpr (sub_pos.mpr hn')
  have hy' : y^2 = 1-z^2 := Real.sq_sqrt (sub_nonneg.mpr hn)
  have hs' : s ≤ u.avg l.upper r.upper := by
    apply le_of_mul_le_mul_right _ hy
    refine le_trans ?_ high
    change s*y ≤ _
    nlinarith only [he,hy',sq_nonneg (s-y),sq_nonneg (c-z)]
  obtain ⟨p,q,hp,hp',hq,hq',e⟩ := u.fill (Law.ordered hl) (Law.ordered hr) lo hs'
  exact ⟨⟨u,eu,p,q,⟨hp,hp'⟩,⟨hq,hq'⟩,e⟩⟩

#print axioms between_laws
end N18.Harmonic
