import N18.Majority.Thirds

/-! # Continuous test functions have the same vertical mean in both copies -/
noncomputable section
namespace N18.Majority

theorem low_range {z : ℝ} (h : 0 ≤ z) (k : z ≤ 1) : 0 ≤ zLow z ∧ zLow z ≤ 1 := by
  unfold zLow
  constructor <;> linarith

theorem high_range {z : ℝ} (h : 0 ≤ z) (k : z ≤ 1) : 0 ≤ zHigh z ∧ zHigh z ≤ 1 := by
  unfold zHigh
  constructor <;> linarith

theorem height_bound_on {f : ℝ → ℝ} {c : ℝ} (h : ∀ z, 0 ≤ z → z ≤ 1 → |f z| ≤ c) :
    |height f| ≤ c :=
  longitude.bound fun z => h _ (Int.fract_nonneg z) (Int.fract_lt_one z).le

theorem threeSlots_bound {f : ℝ → ℝ} {c : ℝ} (h : ∀ z, 0 ≤ z → z ≤ 1 → |f z| ≤ c) :
    |threeSlots f| ≤ c := by
  refine height_bound_on fun x hx hk => ?_
  have l := low_range hx hk
  have r := high_range hx hk
  have u := abs_le.mp (h _ l.1 l.2)
  have v := abs_le.mp (h _ r.1 r.2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem threeSlots_sub (f g : ℝ → ℝ) :
    threeSlots (fun z => f z-g z) = threeSlots f - threeSlots g := by
  simp only [threeSlots_eq,height.sub]
  ring

theorem balanced_continuous {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc 0 1)) :
    threeSlots f = height f := by
  have a : Spherical.Adequate BalancedHeight :=
    ⟨.fixed,fun x y => x.add y,.mul,fun x y => .hinge x y⟩
  by_contra ne
  have d := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨g,hg,e⟩ := Spherical.approximate a h (div_pos d (by norm_num : (0:ℝ)<3))
  have l := threeSlots_bound (f:=fun x => g x-f x) e
  have r := height_bound_on (f:=fun x => g x-f x) e
  rw [threeSlots_sub,hg] at l
  rw [height.sub] at r
  have k := abs_sub_le (threeSlots f) (height g) (height f)
  rw [abs_sub_comm (threeSlots f) (height g)] at k
  linarith only [l,r,d,k]

theorem equal_halves {f : Test}
    (h : ContinuousOn (fun z => longitude (f z)) (Set.Icc 0 1)) :
    wholeSouth f = wholeNorth f := balanced_continuous h

#print axioms equal_halves
end N18.Majority
