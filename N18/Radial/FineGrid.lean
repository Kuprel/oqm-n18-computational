import N18.Radial.FifthGrid

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

def fineLow : List ℕ :=
  [18323,36639,54944,73230,91491,109721,127915,146066,164168,182214,200200,
  218118,235963,253729,271410,288999,306491,323881,341162,358328,375374,392294,
  409082,425733,442241,458600,474805,490851,506733,522444,537979,553334,568503,
  583482,598264,612846,627222,641387,655337,669067,682572,695848,708891,721695,
  734257,746572,758637,770447,781999,793288,804311,815063,825542,835744,845665,
  855302,864652,873712,882478,890948,899119,906988,914553,921810,928758,935394,
  941716,947722,953410,958777,963823,968545,972942,977012,980754,984167,987249,
  990000]
def fineHigh : List ℕ :=
  [992341,994371,996090,997497,998592,999374,999843,1000000]

theorem fine_low_spacing : fineChain 990000 0 fineLow = true := by decide +kernel
theorem fine_high_spacing : fineChain 1000000 990000 fineHigh = true := by decide +kernel

theorem fine_upper {g : ℝ → ℝ} {a b : ℕ} {v : List ℕ} {K A y : ℝ}
    (h : fineChain b a v = true) (hK : 0 ≤ K) (hu : Bounded g K a b)
    (hs : Nodes g A (a::v)) (hy : y ∈ Icc (angle a) (angle b)) :
    g y ≤ -A + K * (19/1000)^2/8 := by
  obtain ⟨i,hi,j,hj,hx,hd⟩ := fineBracket h hy.1 hy.2
  have hle := hx.1.trans hx.2
  have p := hu _ _ (fineBounds h hi).1 hle (fineBounds h hj).2
  have q := pow_le_pow_left₀ (sub_nonneg.mpr hle) hd 2
  have f := segment p hK (hs i hi) (hs j hj) hx
  linarith only [f,mul_le_mul_of_nonneg_left q hK]

structure FineGrid (g : ℝ → ℝ → ℝ) (a b : ℕ) (v : List ℕ) : Prop where
  first : Nodes (g 0) (1/1800) (a::v)
  second : Nodes (g (3/200)) (1/2050) (a::v)
  third : Nodes (g (3/100)) (1/2300) (a::v)
  fourth : Nodes (g (9/200)) (1/2600) (a::v)
  fifth : Nodes (g (3/50)) (1/4000) (a::v)
  b₀ : Bounded (g 0) (28/5) a b
  b₁ : Bounded (g (3/200)) (9/2) a b
  b₂ : Bounded (g (3/100)) (18/5) a b
  b₃ : Bounded (g (9/200)) (29/10) a b
  b₄ : Bounded (g (3/50)) (271/100) a b
  c₀ : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 8 0 (3/200)
  c₁ : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 7 (3/200) (3/100)
  c₂ : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) (32/5) (3/100) (9/200)
  c₃ : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) (61/10) (9/200) (3/50)

theorem FineGrid.bound {g : ℝ → ℝ → ℝ} {a b : ℕ} {l : List ℕ}
    (q : FineGrid g a b l) (hl : fineChain b a l = true)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle a) (angle b)) :
    g c y ≤ -1/200000 := by
  have m : g (3/100) y ≤ -1/200000 - (163/10000)^2 := by
    linarith only [fine_upper hl (by norm_num) q.b₂ q.third hy]
  rcases le_total c (3/100) with e|e
  · have f : g (3/200) y ≤ -1/200000 - (167/10000)^2 := by
      linarith only [fine_upper hl (by norm_num) q.b₁ q.second hy]
    rcases le_total c (3/200) with d|d
    · have k : g 0 y ≤ -1/200000 - (172/10000)^2 := by
        linarith only [fine_upper hl (by norm_num) q.b₀ q.first hy]
      exact unequal (g := fun u => g u y) (q.c₀ y hy) k f (by norm_num) ⟨hc.1,d⟩
    · exact unequal (g := fun u => g u y) (q.c₁ y hy) f m (by norm_num) ⟨d,e⟩
  · have f : g (9/200) y ≤ -1/200000 - (157/10000)^2 := by
      linarith only [fine_upper hl (by norm_num) q.b₃ q.fourth hy]
    rcases le_total c (9/200) with d|d
    · exact unequal (g := fun u => g u y) (q.c₂ y hy) m f (by norm_num) ⟨e,d⟩
    · have k : g (3/50) y ≤ -1/200000 - (110/10000)^2 := by
        linarith only [fine_upper hl (by norm_num) q.b₄ q.fifth hy]
      exact unequal (g := fun u => g u y) (q.c₃ y hy) f k (by norm_num) ⟨d,hc.2⟩

theorem fine_grid {g h : ℝ → ℝ → ℝ}
    (gl : FineGrid g 0 990000 fineLow) (gh : FineGrid h 990000 1000000 fineHigh)
    {c t : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (ht : t ∈ Icc (0:ℝ) 1) :
    (if t < 99/100 then g else h) c (arcsin t) ≤ -1/200000 := by
  split
  · rename_i hlt
    apply gl.bound fine_low_spacing hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.1]
  · rename_i hge
    apply gh.bound fine_high_spacing hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.2]

#print axioms fine_grid
end
end N18.Interpolation.Chord
