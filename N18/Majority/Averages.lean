import N18.Majority.Limits

/-! # A normalized positive functional on finite sums of translates -/
noncomputable section
namespace N18.Majority.Means

def flat (r : ℝ) : bounded := ⟨fun _ => r,Limited.const _⟩

def constants : Submodule ℝ bounded where
  carrier := {v | ∀ t, v.val t = v.val 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro f g hf hg t
    change f.val t + g.val t = f.val 0 + g.val 0
    rw [hf t, hg t]
  smul_mem' := by
    intro c f hf t
    change c*f.val t = c*f.val 0
    rw [hf t]

def base : bounded →ₗ.[ℝ] ℝ :=
  ⟨constants,⟨⟨fun v => v.val.val 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩⟩

def scalar (r : ℝ) : base.domain := ⟨flat r,fun _ => rfl⟩

theorem normalized_cone :
    ∃ L : Space →ₗ[ℝ] ℝ, (∀ c, L (fun _ => c) = c) ∧
      ∀ f, Limited f → EventuallyPositive f → 0 ≤ L f := by
  have hp (x : base.domain) (hx : (x:bounded) ∈ cone) : 0 ≤ base x := by
    obtain ⟨ι,t,n,w,h⟩ := (show EventuallyPositive x.val.val from hx)
    have ht : ∀ r, x.val.val r = x.val.val 0 := x.property
    have hk : 0 ≤ ∑ _i : ι, x.val.val 0 := by
      convert h 0 using 1
      exact Finset.sum_congr rfl (fun i _ => (ht _).symm)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hk
    exact nonneg_of_mul_nonneg_right hk (Nat.cast_pos.mpr Fintype.card_pos)
  have hd (v : bounded) : ∃ u : base.domain, (u:bounded)+v ∈ cone := by
    obtain ⟨b,h⟩ := (show Limited v.val from v.property)
    refine ⟨scalar b,ep_of_nonneg ?_⟩
    intro x
    change 0 ≤ b+v.val x
    linarith only [(abs_le.mp (h x)).1]
  obtain ⟨g,hg,hk⟩ := riesz_extension cone base hp hd
  obtain ⟨L,hl⟩ := g.exists_extend
  have eq (f : bounded) : L f.val = g f := DFunLike.congr_fun hl f
  refine ⟨L,fun c => (eq (flat c)).trans (hg (scalar c)),?_⟩
  intro f h k
  rw [show L f = g ⟨f,h⟩ from eq ⟨f,h⟩]
  exact hk _ k

theorem telescope (f : Space) (x a e : ℝ) (n : ℕ) :
    ∑ i : Fin n, (e + f ((x+(i.val:ℝ)*a)+a)-f (x+(i.val:ℝ)*a)) =
      n*e + f (x+(n:ℝ)*a) - f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_add,Nat.cast_one]
    rw [show x+((n:ℝ)+1)*a = (x+n*a)+a by ring]
    ring

theorem translate_ep {f : Space} (hf : Limited f) (a : ℝ) {e : ℝ} (he : 0 < e) :
    EventuallyPositive (fun x => e+f (x+a)-f x) := by
  obtain ⟨b,h⟩ := hf
  obtain ⟨n,hn⟩ := exists_nat_gt (2*b/e)
  have k := (div_lt_iff₀ he).mp hn
  have hp : 0 < n := by
    by_contra! bad
    rw [show n = 0 by omega,Nat.cast_zero] at k
    linarith only [k,(abs_nonneg _).trans (h 0)]
  let : NeZero n := ⟨hp.ne'⟩
  refine ⟨Fin n,inferInstance,inferInstance,fun i => (i.val:ℝ)*a,fun x => ?_⟩
  rw [telescope]
  linarith only [k,(abs_le.mp (h x)).2,(abs_le.mp (h (x+(n:ℝ)*a))).1]

#print axioms normalized_cone
end N18.Majority.Means
