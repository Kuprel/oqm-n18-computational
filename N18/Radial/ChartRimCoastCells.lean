import N18.Radial.ChartTinyCoastOuter
import N18.Radial.ChartRimTip

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Real

namespace CoastCells

def heights : List ℕ := [999999865202,999999985022]
def biases : List ℕ := [69286,69571,69857]

theorem present : heights.all (fun i => p89_3.heights.contains i) = true ∧
    biases.all (fun i => p89_3.biases.contains i) = true ∧
    p89_3.da = 174 ∧ p89_3.dc = 144 ∧
    (heights.product biases).Nodup ∧ (heights.product biases).length = 6 := by
  decide +kernel

theorem bound {a : ℕ} (ha : a ∈ heights) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : |arcsin t - arc a| ≤ rad p89_3.da) : 1999999/2000000 ≤ t := by
  have u := (abs_sub_le_iff.mp ((abs_cos_sub_cos_le _ _).trans h)).1
  rw [arc,cos_arcsin,cos_arcsin] at u
  have v : √(1-((a:ℝ)/1000000000000)^2) ≤ 52/100000 := by
    simp only [heights,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> rw [sqrt_le_iff] <;> norm_num
  have low : 0 ≤ 1 - t^2 := by nlinarith only [ht.1,ht.2]
  have aux : √(1-t^2) ≤ 7/10000 := by
    rw [present.2.2.1] at u
    norm_num [rad] at u
    linarith only [u,v]
  have s := pow_le_pow_left₀ (sqrt_nonneg _) aux 2
  rw [sq_sqrt low] at s
  by_contra! bad
  have e := pow_lt_pow_left₀ bad ht.1 (show 2 ≠ 0 by norm_num)
  linarith only [s,e]

/-- The upper two tilt cells and upper three bias cells of the polar panel. -/
theorem paid {a b : ℕ} (ha : a ∈ heights) (hb : b ∈ biases)
    {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)
    (h : |arcsin t - arc a| ≤ rad p89_3.da) (k : |2*p-1-rad b| ≤ rad p89_3.dc)
    {E : Set Frame} (he : Shape E) : Bridge.paid hp hq ht E := by
  refine Tiny.Ridge.Coast.paid hp hq ht ?_ (bound ha ht h) he
  rw [present.2.2.2.1] at k
  simp only [biases,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl <;>
    norm_num [N18.bias,rad,abs_le] at k ⊢ <;> linarith only [k.1]

end CoastCells

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
