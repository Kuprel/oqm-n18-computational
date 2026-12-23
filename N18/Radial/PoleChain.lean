import N18.Radial.Fractional

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

/-- Heights and slack parameters, both in millionths. -/
abbrev PolePoint := ℕ × ℕ

def poleStep (k z : ℕ) (p q : PolePoint) : Bool :=
  decide (p.1 ≤ q.1 ∧ q.1 ≤ 1000000 ∧ 0 < z ∧ z ≤ 1000000 ∧
    (z*1000000 - p.1*q.1)^2 ≤
      (1000000000000 - p.1^2)*(1000000000000 - q.1^2) ∧
    k * (1000000000000 - z^2) * 1000000000000 ≤
      200 * (p.2 + q.2)^2 * z^2)

theorem poleStep_spec {a b u v k z : ℕ}
    (h : poleStep k z (a,u) (b,v) = true) :
    angle a ≤ angle b ∧
    (k:ℝ)/100 * (angle b - angle a)^2/2 ≤ ((u:ℝ)/1000000 + v/1000000)^2 := by
  obtain ⟨hab,hb,hz,hz',hs,hw⟩ := of_decide_eq_true h
  change a ≤ b at hab
  change b ≤ 1000000 at hb
  change (z*1000000 - a*b)^2 ≤
    (1000000000000 - a^2)*(1000000000000 - b^2) at hs
  change k * (1000000000000 - z^2) * 1000000000000 ≤ 200 * (u+v)^2 * z^2 at hw
  have ha := hab.trans hb
  have h0 : (a:ℝ) ≤ 1000000 := by exact_mod_cast ha
  have h1 : (b:ℝ) ≤ 1000000 := by exact_mod_cast hb
  have h2 : (a:ℝ) ≤ b := by exact_mod_cast hab
  have h3 : a^2 ≤ 1000000000000 := Nat.pow_le_pow_left ha 2
  have h4 : b^2 ≤ 1000000000000 := Nat.pow_le_pow_left hb 2
  let x : ℝ := a/1000000
  let y : ℝ := b/1000000
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨by unfold x; positivity,by unfold x; linarith⟩
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by unfold y; positivity,by unfold y; linarith⟩
  have hxy : x ≤ y := by unfold x y; linarith
  refine ⟨arcsin_le_arcsin hxy,?_⟩
  have hg : z/1000000 ≤ cos (angle b - angle a) := by
    change (z:ℝ)/1000000 ≤ cos (arcsin y - arcsin x)
    rw [cos_sub,cos_arcsin,cos_arcsin,sin_arcsin (by linarith [hy.1]) hy.2,
      sin_arcsin (by linarith [hx.1]) hx.2]
    by_cases hn : z*1000000 ≤ a*b
    · have hr : ((z:ℝ)*1000000) ≤ a*b := by exact_mod_cast hn
      have ht : (z:ℝ)/1000000 ≤ y*x := by unfold x y; linarith
      exact ht.trans (le_add_of_nonneg_left (by positivity))
    have hn' := le_of_not_ge hn
    have hsq : (((z:ℝ)*1000000) - a*b)^2 ≤
        (1000000000000 - (a:ℝ)^2)*(1000000000000 - (b:ℝ)^2) := by
      have hnat := Nat.cast_le (α := ℝ) |>.mpr hs
      push_cast [Nat.cast_sub hn', Nat.cast_sub h3, Nat.cast_sub h4] at hnat
      exact hnat
    have ht : ((z:ℝ)/1000000 - y*x)^2 ≤
        (√(1-y^2) * √(1-x^2))^2 := by
      rw [mul_pow,sq_sqrt (by nlinarith [hy.1,hy.2] : 0 ≤ 1-y^2),
        sq_sqrt (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2)]
      unfold x y
      linarith only [hsq]
    have ht' := le_of_sq_le_sq ht (by positivity)
    linarith only [ht']
  have p : z^2 ≤ 1000000000000 := Nat.pow_le_pow_left hz' 2
  have hnat := Nat.cast_le (α := ℝ) |>.mpr hw
  push_cast [Nat.cast_sub p] at hnat
  have hwide : angle b - angle a ≤ π := by
    change arcsin y - arcsin x ≤ π
    linarith only [arcsin_le_pi_div_two y,arcsin_nonneg.mpr hx.1,pi_pos]
  have hlow := sub_nonneg.mpr (arcsin_le_arcsin hxy)
  change 0 ≤ angle b - angle a at hlow
  have hcos := hg.trans (cos_le_one_div_sqrt_sq_add_one
    (by linarith only [hlow,pi_pos]) (by linarith only [hwide,pi_pos]))
  rw [le_div_iff₀ (by positivity)] at hcos
  have sq := pow_le_pow_left₀ (by positivity) hcos 2
  rw [mul_pow,sq_sqrt (by positivity)] at sq
  have pos : (0:ℝ) < z := by exact_mod_cast hz
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  linarith only [hnat,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) k)]

def poleCheck (k b : ℕ) (p : PolePoint) (ps : List PolePoint) : Bool :=
  ps.foldr (fun q next t => (poleStep k 999840 t q || poleStep k 999958 t q) &&
    next q) (fun t => decide (t.1 = b)) p

def poleMargins (g : ℝ → ℝ) (R : ℝ) (ps : List PolePoint) : Prop :=
  ∀ p ∈ ps, g (angle p.1) ≤ R - ((p.2:ℝ)/1000000)^2

theorem poleSeries {g : ℝ → ℝ} {R : ℝ} {k b : ℕ} {p : PolePoint} {ps : List PolePoint}
    (check : poleCheck k b p ps = true)
    (hs : poleMargins g R (p::ps))
    (cv : Bounded g ((k:ℝ)/100) p.1 b) :
    angle p.1 ≤ angle b ∧ ∀ y ∈ Icc (angle p.1) (angle b), g y ≤ R := by
  induction ps generalizing p with
  | nil =>
    have h : p.1 = b := of_decide_eq_true check
    subst b
    refine ⟨le_rfl,fun y hy => ?_⟩
    rw [le_antisymm hy.2 hy.1]
    exact (hs p (List.mem_singleton_self _)).trans (sub_le_self _ (sq_nonneg _))
  | cons q qs ih =>
    obtain ⟨h,hq⟩ := (Bool.and_eq_true ..).mp check
    have spec : angle p.1 ≤ angle q.1 ∧
        (k:ℝ)/100 * (angle q.1 - angle p.1)^2/2 ≤
          ((p.2:ℝ)/1000000 + q.2/1000000)^2 := by
      rcases (Bool.or_eq_true ..).mp h with h|h <;> exact poleStep_spec h
    have hu := ih (p := q) hq (fun t ht => hs t (List.mem_cons_of_mem _ ht))
      (fun l r hl => cv l r (spec.1.trans hl))
    refine ⟨spec.1.trans hu.1,fun y hy => ?_⟩
    rcases le_total y (angle q.1) with e|e
    · exact unequal (cv _ _ le_rfl spec.1 hu.1)
        (hs p (by simp)) (hs q (by simp)) spec.2 ⟨hy.1,e⟩
    · exact hu.2 y ⟨e,hy.2⟩

#print axioms poleSeries
end
end N18.Interpolation.Chord
