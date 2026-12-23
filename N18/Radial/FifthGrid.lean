import N18.Radial.QuarterGrid

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

/-- The first four bias values share a coarse angular grid. At the fifth
value we can use narrower intervals or tighter derivative bounds. -/
structure InitialFour (g : ℝ → ℝ → ℝ) (a b : ℕ) (v : List ℕ) : Prop where
  first : Nodes (g 0) (1/860) (a::v)
  second : Nodes (g (3/200)) (1/950) (a::v)
  third : Nodes (g (3/100)) (1/1080) (a::v)
  fourth : Nodes (g (9/200)) (1/1250) (a::v)
  b₀ : Bounded (g 0) (28/5) a b
  b₁ : Bounded (g (3/200)) (9/2) a b
  b₂ : Bounded (g (3/100)) (18/5) a b
  b₃ : Bounded (g (9/200)) (29/10) a b
  c₀ : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 8 0 (3/200)
  c₁ : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 7 (3/200) (3/100)
  c₂ : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) (32/5) (3/100) (9/200)

theorem InitialFour.bound {g : ℝ → ℝ → ℝ} {a b : ℕ} {l : List ℕ}
    (q : InitialFour g a b l) (hl : chain b a l = true)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle a) (angle b)) :
    (c ≤ 9/200 → g c y ≤ -1/200000) ∧ g (9/200) y ≤ -1/200000 - (172/10000)^2 := by
  have d : g (9/200) y ≤ -1/200000 - (172/10000)^2 := by
    linarith only [coarse hl (by norm_num) q.b₃ q.fourth hy]
  refine ⟨?_,d⟩
  intro upper
  have z : g (3/100) y ≤ -1/200000 - (17/1000)^2 := by
    linarith only [coarse hl (by norm_num) q.b₂ q.third hy]
  rcases le_total c (3/100) with h|h
  · have f : g (3/200) y ≤ -1/200000 - (164/10000)^2 := by
      linarith only [coarse hl (by norm_num) q.b₁ q.second hy]
    rcases le_total c (3/200) with j|j
    · have k : g 0 y ≤ -1/200000 - (14/1000)^2 := by
        linarith only [coarse hl (by norm_num) q.b₀ q.first hy]
      exact unequal (g := fun u => g u y) (q.c₀ y hy) k f (by norm_num) ⟨hc.1,j⟩
    · exact unequal (g := fun u => g u y) (q.c₁ y hy) f z (by norm_num) ⟨j,h⟩
  · exact unequal (g := fun u => g u y) (q.c₂ y hy) z d (by norm_num) ⟨h,upper⟩

structure FifthGrid (g : ℝ → ℝ → ℝ) : Prop where
  start : InitialFour g 0 990000 lowerGrid
  bound : Bounded (g (3/50)) (271/100) 0 990000
  low : Nodes (g (3/50)) (1/1620) (0::baseGrid)
  middle : Nodes (g (3/50)) (1/4600) (458600::denseGrid)
  high : Nodes (g (3/50)) (1/1620) (815063::outerGrid)
  edge : Nodes (g (3/50)) (1/2100) [977012,984167,990000]
  full : ∀ y ∈ Icc (angle 0) (angle 977012),
    Support (fun c => g c y) (61/10) (9/200) (3/50)
  tip : ∀ y ∈ Icc (angle 977012) (angle 990000),
    Support (fun c => g c y) (23/10) (9/200) (3/50)

theorem FifthGrid.control {g : ℝ → ℝ → ℝ} (h : FifthGrid g)
    {y : ℝ} (hy : y ∈ Icc (angle 0) (angle 977012)) :
    g (3/50) y ≤ -1/200000 - (94/10000)^2 := by
  rcases le_total y (angle 458600) with ha|ha
  · have z := coarse base_spacing (by norm_num) (h.bound.shrink le_rfl (by decide)) h.low
      (show y ∈ Icc (angle 0) (angle 458600) from ⟨hy.1,ha⟩)
    linarith only [z]
  rcases le_total y (angle 815063) with hb|hb
  · have z := dense (K := 271/100) (by norm_num)
      (h.bound.shrink (by decide) (by decide)) h.middle
      (show y ∈ Icc (angle 458600) (angle 815063) from ⟨ha,hb⟩)
    linarith only [z]
  · have z := coarse outer_spacing (by norm_num) (h.bound.shrink (by decide) (by decide))
      h.high (show y ∈ Icc (angle 815063) (angle 977012) from ⟨hb,hy.2⟩)
    linarith only [z]

theorem FifthGrid.result {g : ℝ → ℝ → ℝ} (h : FifthGrid g)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle 0) (angle 990000)) :
    g c y ≤ -1/200000 := by
  have start := h.start.bound lower_spacing hc hy
  rcases le_total c (9/200) with hm|hm
  · exact start.1 hm
  rcases le_total y (angle 977012) with ha|ha
  · have hi : y ∈ Icc (angle 0) (angle 977012) := ⟨hy.1,ha⟩
    exact unequal (g := fun u => g u y) (h.full _ hi) start.2 (h.control hi)
      (by norm_num) ⟨hm,hc.2⟩
  · have hi : y ∈ Icc (angle 977012) (angle 990000) := ⟨ha,hy.2⟩
    have z := coarse near_spacing (by norm_num) (h.bound.shrink (by decide) le_rfl)
      h.edge hi
    exact unequal (g := fun u => g u y) (v := 0) (h.tip _ hi) start.2
      (by linarith only [z]) (by norm_num) ⟨hm,hc.2⟩

structure FifthPolar (g : ℝ → ℝ → ℝ) : Prop where
  start : InitialFour g 990000 1000000 upperGrid
  bound : Bounded (g (3/50)) (271/100) 990000 1000000
  finish : Nodes (g (3/50)) (1/2100) (990000::upperGrid)
  tip : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => g c y) (23/10) (9/200) (3/50)

theorem FifthPolar.result {g : ℝ → ℝ → ℝ} (h : FifthPolar g)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle 990000) (angle 1000000)) :
    g c y ≤ -1/200000 := by
  have start := h.start.bound upper_spacing hc hy
  rcases le_total c (9/200) with hm|hm
  · exact start.1 hm
  have z := coarse upper_spacing (by norm_num) h.bound h.finish hy
  exact unequal (g := fun u => g u y) (v := 0) (h.tip _ hy) start.2
    (by linarith only [z]) (by norm_num) ⟨hm,hc.2⟩

theorem fifth_grid {g h : ℝ → ℝ → ℝ}
    (gl : FifthGrid g) (gh : FifthPolar h)
    {c t : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (ht : t ∈ Icc (0:ℝ) 1) :
    (if t < 99/100 then g else h) c (arcsin t) ≤ -1/200000 := by
  split
  · rename_i hlt
    apply gl.result hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.1]
  · rename_i hge
    apply gh.result hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.2]

end
end N18.Interpolation.Chord
