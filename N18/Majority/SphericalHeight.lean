import N18.Majority.Margins
import N18.Harmonic.Sphere
import N18.LatitudeMesh

/-!
# Uniform approximation by combinations of shifted positive parts

The functions used to transfer the height distribution are made of a
constant and multiples of continuous ramps, one on each grid interval.
-/
noncomputable section
namespace N18.Majority.Spherical
open Set

structure Adequate (P : (ℝ → ℝ) → Prop) : Prop where
  fixed : ∀ c, P (fun _ => c)
  add : ∀ {f g}, P f → P g → P (fun x => f x + g x)
  mul : ∀ (c : ℝ) {f}, P f → P (fun x => c * f x)
  hinge : ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 → P (fun x => max (x-b) 0)

variable {P : (ℝ → ℝ) → Prop} {f g : ℝ → ℝ} {a b : ℝ}

theorem Adequate.sub (h : Adequate P) (hf : P f) (hg : P g) :
    P (fun x => f x - g x) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using h.add hf (h.mul (-1) hg)

def segment (a b z : ℝ) :=
  (max (z-a) 0 - max (z-b) 0) / (b-a)

theorem Adequate.segment (h : Adequate P) (ha : 0 ≤ a) (e : a < b) (hb : b ≤ 1) :
    P (Spherical.segment a b) := by
  unfold Spherical.segment
  simp only [div_eq_inv_mul]
  exact h.mul _ (h.sub (h.hinge ha (e.le.trans hb)) (h.hinge (ha.trans e.le) hb))

def interpolate (f g : ℝ → ℝ) (a b z : ℝ) := g z + (f b-f a)*segment a b z

theorem interpolate_left {z : ℝ} (e : a < b) (h : z ≤ a) :
    interpolate f g a b z = g z := by
  simp [interpolate,segment,max_eq_right (sub_nonpos.mpr h),
    max_eq_right (sub_nonpos.mpr (h.trans e.le))]

theorem interpolate_right {z : ℝ} (e : a < b) (h : b ≤ z) (hg : g z = f a) :
    interpolate f g a b z = f b := by
  rw [interpolate,segment,max_eq_left (sub_nonneg.mpr (e.le.trans h)),
    max_eq_left (sub_nonneg.mpr h),show z-a-(z-b)=b-a by ring,
    div_self (sub_pos.mpr e).ne',hg]
  ring

theorem interpolate_mid {z ε : ℝ} (e : a < b) (hz : a ≤ z) (hz' : z ≤ b)
    (hg : g z = f a) (hl : |f a-f z| ≤ ε) (hr : |f b-f z| ≤ ε) :
    |interpolate f g a b z - f z| ≤ ε := by
  let t := (z-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz) (sub_pos.mpr e).le
  have hs : t ≤ 1 := (div_le_one (sub_pos.mpr e)).mpr (by linarith)
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr hs
  rw [interpolate,segment,max_eq_left (sub_nonneg.mpr hz),max_eq_right (sub_nonpos.mpr hz'),
    sub_zero,hg,show f a+(f b-f a)*((z-a)/(b-a))-f z =
    (1-t)*(f a-f z)+t*(f b-f z) by unfold t;ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht',abs_of_nonneg ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl ht')
    (mul_le_mul_of_nonneg_left hr ht)).trans_eq (by unfold t;ring)

private theorem approximate_steps (h : Adequate P) {ε : ℝ} (he : 0 < ε)
    {δ : ℝ} (q : ℝ) (hq : 0 < q) (hl : q < δ)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| < δ → |f x - f y| ≤ ε)
    (k : ℕ) (hk : k*q ≤ 1) :
    ∃ g : ℝ → ℝ, P g ∧ (∀ z, 0 ≤ z → z ≤ k*q → |g z-f z| ≤ ε) ∧
      ∀ z, k*q ≤ z → g z = f (k*q) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact ⟨_,h.fixed (f 0),fun z a b => by rw [le_antisymm b a,sub_self,abs_zero];exact he.le,
      fun _ _ => rfl⟩
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk ⊢
    let a := (k:ℝ)*q
    have ha : 0 ≤ a := by unfold a;positivity
    have e : a < a+q := lt_add_of_pos_right _ hq
    obtain ⟨g,hg,w,v⟩ := ih (e.le.trans hk)
    refine ⟨interpolate f g a (a+q),h.add hg (h.mul _ (h.segment ha e hk)),?_,
      fun z h => interpolate_right e h (v z (e.le.trans h))⟩
    intro z hz hz'
    rcases le_total z a with p|p
    · rw [interpolate_left e p]
      exact w z hz p
    · have iz : z ∈ Icc (0:ℝ) 1 := ⟨hz,hz'.trans hk⟩
      exact interpolate_mid e p hz' (v z p)
        (hc _ ⟨ha,e.le.trans hk⟩ z iz (by rw [abs_of_nonpos (sub_nonpos.mpr p)]; unfold a at *; linarith))
        (hc _ ⟨ha.trans e.le,hk⟩ z iz (by rw [abs_of_nonneg (sub_nonneg.mpr hz')]; unfold a at *; linarith))

theorem approximate (h : Adequate P) (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ → ℝ, P g ∧ ∀ z, 0 ≤ z → z ≤ 1 → |g z - f z| ≤ ε := by
  obtain ⟨δ,hd,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  have e : ((n+1:ℕ) : ℝ)*(1/((n:ℝ)+1)) = 1 := by
    push_cast
    field_simp
  have k := approximate_steps h he _ (by positivity) hn
    (f:=f) (fun x hx y hy xy => by
      simpa only [Real.dist_eq] using (hc x hx y hy (by simpa only [Real.dist_eq] using xy)).le)
    (n+1) e.le
  rw [e] at k
  obtain ⟨g,hg,w,_⟩ := k
  exact ⟨g,hg,w⟩

theorem hinge_mean (ha : 0 ≤ a) (hb : a ≤ 1) :
    height (fun x => max (x-a) 0) = (1-a)^2/2 := by
  have h (x : ℝ) : max (x-a) 0 = (x-a) + (a*below a x - x*below a x) := by
    unfold below
    split
    next e => rw [max_eq_right (sub_nonpos.mpr e.le)];ring
    next e => rw [max_eq_left (sub_nonneg.mpr (le_of_not_gt e))];ring
  simp only [h]
  rw [height.add,height.sub,height.sub,height.mul,below_first ha hb,height_below ha hb,
    height_one,height.fixed]
  ring

#print axioms approximate
end N18.Majority.Spherical
