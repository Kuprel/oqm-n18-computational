import N18.Radial.Adaptive

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

/-- For the last interval of biases, the middle inclinations use a
finer mesh, and high inclinations use a sharper curvature estimate. -/
structure EquatorialGrid (g : ℝ → ℝ → ℝ) : Prop where
  initial : Initial g 0 990000 lowerGrid
  regularity : Bounded (g (3/50)) (271/100) 0 990000
  base : Nodes (g (3/50)) (1/1250) (0::baseGrid)
  middle : Nodes (g (3/50)) (1/2300) (458600::denseGrid)
  outer : Nodes (g (3/50)) (1/1250) (815063::endGrid)
  tip : Nodes (g (3/50)) (1/2020) [984167,990000]
  wideBound : ∀ y ∈ Icc (angle 0) (angle 984167),
    Support (fun c => g c y) (131/20) (3/100) (3/50)
  tipBound : ∀ y ∈ Icc (angle 984167) (angle 990000),
    Support (fun c => g c y) (23/10) (3/100) (3/50)

def polarBase : List ℕ := [994371,997497,999374]

theorem polar_spacing : chain 999374 990000 polarBase = true := by decide +kernel

structure PolarGrid (g : ℝ → ℝ → ℝ) : Prop where
  initial : Initial g 990000 1000000 upperGrid
  regularity : Bounded (g (3/50)) (271/100) 990000 1000000
  near : Nodes (g (3/50)) (1/2020) (990000::polarBase)
  pole : g (3/50) (angle 1000000) ≤ -1/2220
  biasBound : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => g c y) (23/10) (3/100) (3/50)

theorem EquatorialGrid.intermediate {g : ℝ → ℝ → ℝ} (h : EquatorialGrid g)
    {y : ℝ} (hy : y ∈ Icc (angle 0) (angle 984167)) :
    g (3/50) y ≤ -1/200000 - (174/10000)^2 := by
  have nn : (0:ℝ) ≤ 271/100 := by norm_num
  rcases le_total y (angle 458600) with ha|ha
  · have e := coarse base_spacing nn
      (h.regularity.shrink (by decide) (by decide)) h.base
      (show y ∈ Icc (angle 0) (angle 458600) from ⟨hy.1, ha⟩)
    linarith only [e]
  rcases le_total y (angle 815063) with hb|hb
  · have e := dense nn (h.regularity.shrink (by decide) (by decide)) h.middle
      (show y ∈ Icc (angle 458600) (angle 815063) from ⟨ha, hb⟩)
    linarith only [e]
  · have e := coarse end_spacing nn
      (h.regularity.shrink (by decide) (by decide)) h.outer
      (show y ∈ Icc (angle 815063) (angle 984167) from ⟨hb, hy.2⟩)
    linarith only [e]

theorem polar_segment {g : ℝ → ℝ → ℝ} {a b : ℕ} {v : List ℕ} {c y : ℝ}
    (h : chain b a v = true)
    (hu : Bounded (g (3/50)) (271/100) a b)
    (hs : Nodes (g (3/50)) (1/2020) (a::v))
    (hy : y ∈ Icc (angle a) (angle b))
    (hp : Support (fun u => g u y) (23/10) (3/100) (3/50))
    (hm : g (3/100) y ≤ -1/200000 - (371/10000)^2)
    (hc : c ∈ Icc (3/100:ℝ) (3/50)) :
    g c y ≤ -1/200000 := by
  have e := coarse h (by norm_num) hu hs hy
  exact unequal (g := fun u => g u y) (v := 0) hp hm (by linarith only [e]) (by norm_num) hc

theorem EquatorialGrid.bound {g : ℝ → ℝ → ℝ} (h : EquatorialGrid g)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle 0) (angle 990000)) :
    g c y ≤ -1/200000 := by
  have e := h.initial.consequence lower_spacing hy hc
  rcases le_total c (3/100) with hm|hm
  · exact e.1 hm
  have hu : c ∈ Icc (3/100:ℝ) (3/50) := ⟨hm,hc.2⟩
  rcases le_total y (angle 984167) with hl|hl
  · exact unequal (g := fun u => g u y) (h.wideBound y ⟨hy.1,hl⟩)
      e.2 (h.intermediate ⟨hy.1,hl⟩) (by norm_num) hu
  · exact polar_segment tip_spacing (h.regularity.shrink (by decide) (by decide))
      h.tip ⟨hl,hy.2⟩ (h.tipBound y ⟨hl,hy.2⟩) e.2 hu

theorem PolarGrid.bound {g : ℝ → ℝ → ℝ} (h : PolarGrid g)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle 990000) (angle 1000000)) :
    g c y ≤ -1/200000 := by
  have e := h.initial.consequence upper_spacing hy hc
  rcases le_total c (3/100) with hm|hm
  · exact e.1 hm
  have hu : c ∈ Icc (3/100:ℝ) (3/50) := ⟨hm,hc.2⟩
  rcases le_total y (angle 999374) with hl|hl
  · exact polar_segment polar_spacing (h.regularity.shrink (by decide) (by decide))
      h.near ⟨hy.1,hl⟩ (h.biasBound y hy) e.2 hu
  · have hle := hl.trans hy.2
    have p := h.regularity _ _ (monotone_angle (by decide : 990000 ≤ 999374)) hle le_rfl
    have left := h.near 999374 (by decide)
    have step := (close_spec (a := 999374) (b := 1000000) (by decide +kernel)).2
    have length := pow_le_pow_left₀ (sub_nonneg.mpr hle) step 2
    have q : g (3/50) y ≤ -1/200000 :=
      unequal (u := 221/10000) (v := 211/10000) p (by linarith only [left])
        (by linarith only [h.pole]) (by linarith only [length]) ⟨hl,hy.2⟩
    exact unequal (g := fun u => g u y) (v := 0) (h.biasBound y hy)
      e.2 (by linarith only [q]) (by norm_num) hu

theorem incidence_grid {g h : ℝ → ℝ → ℝ} (gl : EquatorialGrid g) (gh : PolarGrid h)
    {c t : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (ht : t ∈ Icc (0:ℝ) 1) :
    (if t < 99/100 then g else h) c (arcsin t) ≤ -1/200000 := by
  split
  · rename_i hlt
    apply gl.bound hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.1]
  · rename_i hge
    apply gh.bound hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.2]

end
end N18.Interpolation.Chord
