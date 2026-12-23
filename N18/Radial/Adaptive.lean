import N18.Radial.Margins

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

def fineClose (a b : ℕ) : Bool :=
  decide (a ≤ b ∧ b ≤ 1000000 ∧ (999821000000 - a*b)^2 ≤
    (1000000000000 - a^2)*(1000000000000 - b^2))

theorem fineClose_spec {a b : ℕ} (h : fineClose a b = true) :
    angle a ≤ angle b ∧ angle b - angle a ≤ 19/1000 := by
  unfold fineClose at h
  obtain ⟨hab,hb,hs⟩ := of_decide_eq_true h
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
  have hg : 999821/1000000 ≤ cos (angle b - angle a) := by
    change (999821:ℝ)/1000000 ≤ cos (arcsin y - arcsin x)
    rw [cos_sub,cos_arcsin,cos_arcsin,sin_arcsin (by linarith [hy.1]) hy.2,
      sin_arcsin (by linarith [hx.1]) hx.2]
    by_cases hn : 999821000000 ≤ a*b
    · have hr : (999821000000:ℝ) ≤ a*b := by exact_mod_cast hn
      have ht : (999821:ℝ)/1000000 ≤ y*x := by unfold x y; linarith
      exact ht.trans (le_add_of_nonneg_left (by positivity))
    have hn' := le_of_not_ge hn
    have hsq : ((999821000000:ℝ) - a*b)^2 ≤
        (1000000000000 - (a:ℝ)^2)*(1000000000000 - (b:ℝ)^2) := by
      have hnat := Nat.cast_le (α := ℝ) |>.mpr hs
      push_cast [Nat.cast_sub hn', Nat.cast_sub h3, Nat.cast_sub h4] at hnat
      exact hnat
    have ht : ((999821:ℝ)/1000000 - y*x)^2 ≤
        (√(1-y^2) * √(1-x^2))^2 := by
      rw [mul_pow,sq_sqrt (by nlinarith [hy.1,hy.2] : 0 ≤ 1-y^2),
        sq_sqrt (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2)]
      unfold x y
      linarith only [hsq]
    have ht' := le_of_sq_le_sq ht (by positivity)
    linarith only [ht']
  have hcos : cos (19/1000) ≤ 999821/1000000 := by
    refine (cos_le_one_div_sqrt_sq_add_one (by linarith [pi_gt_three])
      (by linarith [pi_gt_three])).trans ?_
    have he : (0:ℝ) < √((19/1000)^2 + 1) := by positivity
    apply (div_le_iff₀ he).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num
  by_contra! hc
  have hh : angle b - angle a ≤ π := by
    change arcsin y - arcsin x ≤ π
    linarith only [arcsin_le_pi_div_two y,arcsin_nonneg.mpr hx.1,pi_pos]
  exact (cos_lt_cos_of_nonneg_of_le_pi (by norm_num) hh hc).not_ge (hcos.trans hg)

def fineChain (z a : ℕ) (v : List ℕ) : Bool :=
  v.foldr (fun b next i => fineClose i b && next b) (fun i => decide (i=z)) a

theorem fineBracket {z : ℕ} {v : List ℕ} {a : ℕ} (hc : fineChain z a v = true)
    {x : ℝ} (hl : angle a ≤ x) (hr : x ≤ angle z) :
    ∃ l ∈ a::v, ∃ r ∈ a::v, x ∈ Icc (angle l) (angle r) ∧ angle r - angle l ≤ 19/1000 := by
  induction v generalizing a with
  | nil =>
    have ha : a=z := of_decide_eq_true hc
    subst a
    exact ⟨z,by simp,z,by simp,⟨hl,hr⟩,by norm_num⟩
  | cons b v ih =>
    obtain ⟨h,g⟩ := Bool.and_eq_true _ _ |>.mp hc
    rcases le_total x (angle b) with hx|hx
    · exact ⟨a,by simp,b,by simp,⟨hl,hx⟩,(fineClose_spec h).2⟩
    obtain ⟨l,hu,r,hw,hx',hs⟩ := ih g hx
    exact ⟨l,List.mem_cons_of_mem _ hu,r,List.mem_cons_of_mem _ hw,hx',hs⟩

theorem fineBounds {a z i : ℕ} {v : List ℕ}
    (hc : fineChain z a v = true) (hi : i ∈ a::v) :
    angle i ∈ Icc (angle a) (angle z) := by
  induction v generalizing a i with
  | nil =>
    have ha : a=z := of_decide_eq_true hc
    simp only [List.mem_singleton] at hi
    simp [hi,ha]
  | cons b v ih =>
    obtain ⟨h,g⟩ := Bool.and_eq_true _ _ |>.mp hc
    have hle := (fineClose_spec h).1
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨le_rfl,hle.trans (ih g (List.mem_cons_self (a := b) (l := v))).2⟩
    · have hx := ih g hi
      exact ⟨hle.trans hx.1,hx.2⟩


def denseGrid : List ℕ := [474805,490851,506733,522444,537979,553334,568503,583482,598264,612846,627222,641387,655337,669067,682572,695848,708891,721695,734257,746572,758637,770447,781999,793288,804311,815063]
def baseGrid : List ℕ := [36639,73230,109721,146066,182214,218118,253729,288999,323881,358328,392294,425733,458600]
def endGrid : List ℕ := [835744,855302,873712,890948,906988,921810,935394,947722,958777,968545,977012,984167]

theorem dense_spacing : fineChain 815063 458600 denseGrid = true := by decide +kernel
theorem base_spacing : chain 458600 0 baseGrid = true := by decide +kernel
theorem end_spacing : chain 984167 815063 endGrid = true := by decide +kernel
theorem tip_spacing : chain 990000 984167 [990000] = true := by decide +kernel

def Nodes (g : ℝ → ℝ) (a : ℝ) (v : List ℕ) : Prop :=
  ∀ i ∈ v, g (angle i) ≤ -a

def Bounded (g : ℝ → ℝ) (K : ℝ) (a b : ℕ) : Prop :=
  ∀ l r, angle a ≤ l → l ≤ r → r ≤ angle b → Support g K l r

theorem coarse {g : ℝ → ℝ} {a b : ℕ} {v : List ℕ} {K A y : ℝ}
    (h : chain b a v = true) (hK : 0 ≤ K) (hu : Bounded g K a b)
    (hs : Nodes g A (a::v)) (hy : y ∈ Icc (angle a) (angle b)) :
    g y ≤ -A + K * (37/1000)^2/8 := by
  obtain ⟨i,hi,j,hj,hx,hd⟩ := bracket h hy.1 hy.2
  have hle := hx.1.trans hx.2
  have p := hu _ _ (chain_bounds h hi).1 hle (chain_bounds h hj).2
  have q := pow_le_pow_left₀ (sub_nonneg.mpr hle) hd 2
  have f := segment p hK (hs i hi) (hs j hj) hx
  linarith only [f,mul_le_mul_of_nonneg_left q hK]

theorem dense {g : ℝ → ℝ} {K A y : ℝ} (hK : 0 ≤ K)
    (hu : Bounded g K 458600 815063) (hs : Nodes g A (458600::denseGrid))
    (hy : y ∈ Icc (angle 458600) (angle 815063)) :
    g y ≤ -A + K * (19/1000)^2/8 := by
  obtain ⟨i,hi,j,hj,hx,hd⟩ := fineBracket dense_spacing hy.1 hy.2
  have hle := hx.1.trans hx.2
  have p := hu _ _ (fineBounds dense_spacing hi).1 hle (fineBounds dense_spacing hj).2
  have q := pow_le_pow_left₀ (sub_nonneg.mpr hle) hd 2
  have f := segment p hK (hs i hi) (hs j hj) hx
  linarith only [f,mul_le_mul_of_nonneg_left q hK]

theorem monotone_angle : Monotone angle := by
  intro i j he
  exact arcsin_le_arcsin (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by norm_num))

theorem Bounded.shrink {g : ℝ → ℝ} {K : ℝ} {a b l r : ℕ} (h : Bounded g K a b)
    (ha : a ≤ l) (hb : r ≤ b) : Bounded g K l r := by
  intro x z hx hle hz
  exact h x z ((monotone_angle ha).trans hx) hle (hz.trans (monotone_angle hb))

/-- Estimates for the first two bias values, using the original inclination grid. -/
structure Initial (g : ℝ → ℝ → ℝ) (a b : ℕ) (v : List ℕ) : Prop where
  atZero : Nodes (g 0) (1/500) (a::v)
  atMiddle : Nodes (g (3/100)) (1/500) (a::v)
  zeroBound : Bounded (g 0) 6 a b
  middleBound : Bounded (g (3/100)) (18/5) a b
  biasBound : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 8 0 (3/100)

theorem Initial.consequence {g : ℝ → ℝ → ℝ} {a b : ℕ} {v : List ℕ}
    (p : Initial g a b v) (h : chain b a v = true) {c y : ℝ}
    (hy : y ∈ Icc (angle a) (angle b)) (hc : c ∈ Icc (0:ℝ) (3/50)) :
    (c ≤ 3/100 → g c y ≤ -1/200000) ∧
    g (3/100) y ≤ -1/200000 - (371/10000)^2 := by
  have ha := coarse h (by norm_num : (0:ℝ) ≤ 6) p.zeroBound p.atZero hy
  have hb := coarse h (by norm_num : (0:ℝ) ≤ 18/5) p.middleBound p.atMiddle hy
  refine ⟨fun H => ?_,by linarith only [hb]⟩
  have hs := segment (R := -97/100000) (p.biasBound _ hy) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb]) (show c ∈ Icc (0:ℝ) (3/100) from ⟨hc.1,H⟩)
  linarith only [hs]

end
end N18.Interpolation.Chord
