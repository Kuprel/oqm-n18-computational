import N18.Offers
import N18.Steering

namespace N18.Interpolation
noncomputable section

/-- A pure direction at Bob for the target state, including maximal entanglement. -/
def conditional {p : ℝ} (_h : 1/2 ≤ p) (h' : p < 1)
    (u : Direction) (a : Bool) : Direction :=
  if hp : 1/2 < p then steer hp h' u a
  else ⟨sign a * u.x, -sign a * u.y, sign a * u.z, by
    rw [mul_pow, mul_pow, mul_pow, neg_sq, sign_sq]
    simpa using u.unit⟩

theorem factor {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1)
    (u v : Direction) (a b : Bool) :
    born p u v a b =
      prior p u a * ((1 + sign b * dot (conditional h h' u a) v) / 2) := by
  by_cases hp : 1/2 < p
  · rw [conditional, dif_pos hp]
    exact born_eq hp h' u v a b
  · have he : p = 1/2 := le_antisymm (le_of_not_gt hp) h
    subst p
    have hs : (2:ℝ) * Real.sqrt (1/2) * Real.sqrt (1-1/2) = 1 := by
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num, mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [conditional, dif_neg hp]
    simp only [born, correlation, hs, prior, den, bias, dot]
    ring

/-- The two preparations share the alphabet and Bob's replies. The offer law
is independent of Alice's input. A preparation may depend on that input. -/
structure Model (ys : Finset Direction) where
  K : Type
  [labels : Fintype K]
  reply : K → Direction → Bool
  pair : Bool → K × K → ℝ
  pair_nonneg : ∀ j k, 0 ≤ pair j k
  pair_one : ∀ j, ∑ k, pair j k = 1
  prepare : Bool → Direction → Direction → K → ℝ
  prep_nonneg : ∀ j u w k, 0 ≤ prepare j u w k
  prep_one : ∀ j u w, ∑ k, prepare j u w k = 1
  pure_law : ∀ j u w, ∀ v ∈ ys, ∀ b,
    ∑ k, prepare j u w k * (if reply k v = b then 1 else 0) =
      (1 + sign b * dot w v) / 2

attribute [instance] Model.labels

variable {p r : ℝ} {xs ys : Finset Direction}

def blend (t x y : ℝ) := (1-t)*x + t*y

theorem blend_nonneg {t x y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ blend t x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx) (mul_nonneg ht hy)

theorem sum_blend {ι : Type} [Fintype ι] (t : ℝ) (x y : ι → ℝ) :
    (∑ i, blend t (x i) (y i)) = blend t (∑ i, x i) (∑ i, y i) := by
  simp only [blend, Finset.sum_add_distrib, Finset.mul_sum]

theorem blend_prior (t : ℝ) (eq : p = blend t (1/2) r) (u : Direction) (a : Bool) :
    blend t (prior (1/2) u a) (prior r u a) = prior p u a := by
  rw [eq]
  unfold prior den bias blend
  ring

namespace Model
variable (M : Model ys) (h : 1/2 ≤ p) (h' : p < 1)

def joint (j : Bool) (q : ℝ) (u : Direction) (x : M.K × Bool) : ℝ :=
  prior q u x.2 * M.prepare j u (conditional h h' u x.2) x.1

theorem joint_one (j : Bool) (q : ℝ) (u : Direction) :
    ∑ i, M.joint h h' j q u i = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [joint, ← Finset.mul_sum, M.prep_one, mul_one]
  simpa [Fintype.sum_bool, add_comm] using prior_add q u

theorem joint_law (j : Bool) (q : ℝ) (u : Direction) {v : Direction} (hv : v ∈ ys)
    (a b : Bool) :
    ∑ i, M.joint h h' j q u i *
      (if (i.2, M.reply i.1 v) = (a,b) then 1 else 0) =
      prior q u a * ((1 + sign b * dot (conditional h h' u a) v) / 2) := by
  rw [← M.pure_law j u _ v hv b, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases a <;> simp [joint]

def offers (t : ℝ) (k : M.K × M.K) := blend t (M.pair false k) (M.pair true k)

def demand (r t : ℝ) (u : Direction) (x : M.K × Bool) :=
  blend t (M.joint h h' false (1/2) u x) (M.joint h h' true r u x)

theorem demand_one (r t : ℝ) (u : Direction) :
    ∑ i, M.demand h h' r t u i = 1 := by
  unfold demand
  rw [sum_blend, joint_one, joint_one]
  unfold blend
  ring

theorem demand_law (t : ℝ) (eq : p = blend t (1/2) r) (u : Direction)
    {v : Direction} (hv : v ∈ ys) (a b : Bool) :
    ∑ i, M.demand h h' r t u i * (if (i.2, M.reply i.1 v) = (a,b) then 1 else 0) =
      born p u v a b := by
  have aux (x y z : ℝ) : blend t x y * z = blend t (x*z) (y*z) := by
    unfold blend
    ring
  simp only [demand, aux]
  rw [sum_blend, M.joint_law h h' _ _ u hv, M.joint_law h h' _ _ u hv,
    ← aux, blend_prior t eq, factor h h']

def Hall (r t : ℝ) (xs : Finset Direction) : Prop :=
  ∀ u ∈ xs, ∀ A : Set M.K,
    ∑ k, {i : M.K × M.K | i.1 ∈ A ∧ i.2 ∈ A}.indicator (M.offers t) k ≤
    ∑ i, {x : M.K × Bool | x.1 ∈ A}.indicator (M.demand h h' r t u) i

theorem toOffers (hr : 1/2 < r) (hr' : r < 1) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (eq : p = blend t (1/2) r) (cuts : M.Hall h h' r t xs) :
    Nonempty (Offers p xs ys) := by
  refine ⟨{
    K := M.K
    I := M.K × M.K
    prob := M.offers t
    nonneg := fun k => blend_nonneg ht ht' (M.pair_nonneg false k) (M.pair_nonneg true k)
    norm := ?_
    offer := fun k b => if b then k.1 else k.2
    reply := M.reply
    mass := M.demand h h' r t
    pos := ?_
    one := fun u _ => M.demand_one h h' r t u
    forced := ?_
    law := fun u _ _ hv a b => M.demand_law h h' t eq u hv a b
  }⟩
  · unfold offers
    rw [sum_blend, M.pair_one, M.pair_one]
    unfold blend
    ring
  · intro u _ x
    have low : 0 ≤ prior (1/2) u x.2 := by norm_num [prior, den, bias]
    have high : 0 ≤ prior r u x.2 := div_nonneg (den_pos hr hr' u x.2).le (by norm_num)
    exact blend_nonneg ht ht' (mul_nonneg low (M.prep_nonneg _ _ _ _))
      (mul_nonneg high (M.prep_nonneg _ _ _ _))
  · intro u hu A
    have e : {k : M.K × M.K | ∀ b : Bool, (if b then k.1 else k.2) ∈ A} =
        {k : M.K × M.K | k.1 ∈ A ∧ k.2 ∈ A} := by
      ext k
      simp [and_comm]
    rw [e]
    exact cuts u hu A
end Model

theorem oneBit (h : 1/2 ≤ p) (hp : p ≤ 53/100)
    (cuts : ∀ xs ys, ∃ M : Model ys,
      M.Hall h (by linarith) (53/100) ((p - 1/2) * (100/3)) xs) :
    OneBit p := by
  apply of_offers
  intro xs ys
  obtain ⟨M, hM⟩ := cuts xs ys
  exact M.toOffers h (by linarith) (by norm_num) (by norm_num)
    ((p - 1/2) * (100/3)) (by linarith) (by linarith) (by unfold blend; ring) hM

end
end N18.Interpolation
