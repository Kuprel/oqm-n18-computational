import N18.Radial.IncidenceGrid

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

def middleGrid : List ℕ := [490851,522444,553334,583482,612846,641387,669067,
  695848,721695,746572,770447,793288,815063]
def outerGrid : List ℕ := [835744,855302,873712,890948,906988,921810,935394,947722,
  958777,968545,977012]

theorem mid_spacing : chain 815063 458600 middleGrid = true := by decide +kernel
theorem outer_spacing : chain 977012 815063 outerGrid = true := by decide +kernel
theorem near_spacing : chain 990000 977012 [984167,990000] = true := by decide +kernel

structure RegularGrid (g : ℝ → ℝ → ℝ) : Prop where
  initial : Initial g 0 990000 lowerGrid
  regularity : Bounded (g (3/50)) (271/100) 0 990000
  last : Nodes (g (3/50)) (1/1250) (0::lowerGrid)
  wideBound : ∀ y ∈ Icc (angle 0) (angle 990000),
    Support (fun c => g c y) (131/20) (3/100) (3/50)

theorem RegularGrid.bound {g : ℝ → ℝ → ℝ} (h : RegularGrid g)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle 0) (angle 990000)) :
    g c y ≤ -1/200000 := by
  have e := h.initial.consequence lower_spacing hy hc
  rcases le_total c (3/100) with hm|hm
  · exact e.1 hm
  have q := coarse lower_spacing (by norm_num) h.regularity h.last hy
  exact unequal (g := fun u => g u y) (v := 174/10000) (h.wideBound _ hy) e.2
    (by linarith only [q]) (by norm_num) ⟨hm,hc.2⟩

/-- One additional bias value is needed only in the central angular band. -/
structure QuarterGrid (g : ℝ → ℝ → ℝ) : Prop where
  initial : Nodes (g 0) (1/500) (0::lowerGrid)
  halfway : Nodes (g (3/100)) (1/645) (0::lowerGrid)
  zeroBound : Bounded (g 0) 6 0 990000
  halfBound : Bounded (g (3/100)) (18/5) 0 990000
  first : ∀ y ∈ Icc (angle 0) (angle 990000), Support (fun c => g c y) 8 0 (3/100)
  regularity : Bounded (g (3/50)) (271/100) 0 990000
  baseHalf : Nodes (g (3/100)) (1/500) (0::baseGrid)
  base : Nodes (g (3/50)) (1/1250) (0::baseGrid)
  extra : Nodes (g (9/200)) (1/1050) (458600::middleGrid)
  extraBound : Bounded (g (9/200)) (29/10) 458600 815063
  middle : Nodes (g (3/50)) (1/4600) (458600::denseGrid)
  outerHalf : Nodes (g (3/100)) (1/500) (815063::outerGrid)
  outer : Nodes (g (3/50)) (1/1250) (815063::outerGrid)
  edge : Nodes (g (3/50)) (1/2020) [977012,984167,990000]
  wideBound : ∀ y ∈ Icc (angle 0) (angle 977012),
    Support (fun c => g c y) (131/20) (3/100) (3/50)
  midBound : ∀ y ∈ Icc (angle 458600) (angle 815063),
    Support (fun c => g c y) (131/20) (3/100) (9/200) ∧
    Support (fun c => g c y) (131/20) (9/200) (3/50)
  tipBound : ∀ y ∈ Icc (angle 977012) (angle 990000),
    Support (fun c => g c y) (23/10) (3/100) (3/50)

theorem QuarterGrid.side {g : ℝ → ℝ → ℝ} (h : QuarterGrid g)
    {a b : ℕ} {v : List ℕ} {c y : ℝ} (chainOK : chain b a v = true) (hb : b ≤ 977012)
    (n : Nodes (g (3/100)) (1/500) (a::v)) (m : Nodes (g (3/50)) (1/1250) (a::v))
    (hy : y ∈ Icc (angle a) (angle b)) (hc : c ∈ Icc (3/100:ℝ) (3/50)) :
    g c y ≤ -1/200000 := by
  have left := Nat.zero_le a
  have right : b ≤ 990000 := hb.trans (by decide)
  have hi := coarse chainOK (by norm_num) (h.halfBound.shrink left right) n hy
  have hj := coarse chainOK (by norm_num) (h.regularity.shrink left right) m hy
  exact unequal (g := fun u => g u y) (u := 371/10000) (v := 174/10000)
    (h.wideBound y ⟨(monotone_angle left).trans hy.1,hy.2.trans (monotone_angle hb)⟩)
    (by linarith only [hi]) (by linarith only [hj]) (by norm_num) hc

theorem QuarterGrid.bound {g : ℝ → ℝ → ℝ} (h : QuarterGrid g)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle 0) (angle 990000)) :
    g c y ≤ -1/200000 := by
  have q := coarse lower_spacing (by norm_num) h.halfBound h.halfway hy
  have half : g (3/100) y ≤ -1/200000 - (304/10000)^2 := by linarith only [q]
  rcases le_total c (3/100) with hm|hm
  · have z := coarse lower_spacing (by norm_num) h.zeroBound h.initial hy
    exact unequal (g := fun u => g u y) (u := 311/10000) (h.first _ hy)
      (by linarith only [z]) half (by norm_num) ⟨hc.1,hm⟩
  have hu : c ∈ Icc (3/100:ℝ) (3/50) := ⟨hm,hc.2⟩
  rcases le_total y (angle 458600) with ha|ha
  · exact h.side base_spacing (by decide) h.baseHalf h.base ⟨hy.1,ha⟩ hu
  rcases le_total y (angle 815063) with hb|hb
  · have step : y ∈ Icc (angle 458600) (angle 815063) := ⟨ha,hb⟩
    have x := coarse mid_spacing (by norm_num) h.extraBound h.extra step
    have extra : g (9/200) y ≤ -1/200000 - (212/10000)^2 := by linarith only [x]
    rcases le_total c (9/200) with hm'|hm'
    · exact unequal (g := fun u => g u y) (h.midBound y step).1
        half extra (by norm_num) ⟨hm,hm'⟩
    · have e := dense (K := 271/100) (by norm_num)
        (h.regularity.shrink (by decide) (by decide)) h.middle step
      exact unequal (g := fun u => g u y) (v := 94/10000) (h.midBound y step).2
        extra (by linarith only [e]) (by norm_num) ⟨hm',hc.2⟩
  rcases le_total y (angle 977012) with hd|hd
  · exact h.side outer_spacing le_rfl h.outerHalf h.outer ⟨hb,hd⟩ hu
  · have z := coarse near_spacing (K := 271/100) (by norm_num)
      (h.regularity.shrink (by decide) le_rfl) h.edge
      (show y ∈ Icc (angle 977012) (angle 990000) from ⟨hd,hy.2⟩)
    exact unequal (g := fun u => g u y) (v := 22/10000) (h.tipBound _ ⟨hd,hy.2⟩)
      half (by linarith only [z]) (by norm_num) hu

theorem combined_grid {g h : ℝ → ℝ → ℝ}
    (gl : EquatorialGrid g ∨ RegularGrid g ∨ QuarterGrid g) (gh : PolarGrid h)
    {c t : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (ht : t ∈ Icc (0:ℝ) 1) :
    (if t < 99/100 then g else h) c (arcsin t) ≤ -1/200000 := by
  split
  · rename_i hlt
    have hy : arcsin t ∈ Icc (angle 0) (angle 990000) := by
      constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.1]
    rcases gl with a|a|a <;> exact a.bound hc hy
  · rename_i hge
    apply gh.bound hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.2]

end
end N18.Interpolation.Chord
