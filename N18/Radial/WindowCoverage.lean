import N18.Radial.WindowCells

namespace N18.Interpolation.LabelLaw.Ball
open Real Set
noncomputable section

namespace Mesh

def strip (t : ℝ) : List Panel := if 99/100 ≤ t then upper else lower

theorem lower_coverage {c t : ℝ} (hc : c ∈ Icc (3/50:ℝ) (7/100))
    (ht : t ∈ Icc (0:ℝ) (99/100)) : ∃ g ∈ lower, Covers g t c := by
  have hi : t ∈ Icc (rad 0) (rad 990000) := by
    constructor <;> norm_num [rad] <;> linarith [ht.1,ht.2]
  exact panels (g := p88_0) (gs := [p88_1,p88_2,p88_3,p88_4,p88_5,p88_6,p88_7])
    lower_check hc hi (by decide +kernel)

theorem upper_coverage {c t : ℝ} (hc : c ∈ Icc (3/50:ℝ) (7/100))
    (ht : t ∈ Icc (99/100:ℝ) 1) : ∃ g ∈ upper, Covers g t c := by
  have hi : t ∈ Icc (rad 990000) (rad 1000000) := by
    constructor <;> norm_num [rad] <;> linarith [ht.1,ht.2]
  exact panels (g := p88_8) (gs := [p88_9,p89_0,p89_1,p89_2,p89_3])
    upper_check hc hi (by decide +kernel)

/-- Every tilt and state parameter on the closed interval belong to
a rectangle in the correct preparation, including the switch at 0.99. -/
theorem coverage {p t : ℝ} (hp : p ∈ Icc (53/100:ℝ) (107/200))
    (ht : t ∈ Icc (0:ℝ) 1) : ∃ g ∈ strip t, Covers g t (2*p-1) := by
  have hc : 2*p-1 ∈ Icc (3/50:ℝ) (7/100) := by constructor <;> linarith [hp.1,hp.2]
  unfold strip
  split
  · exact upper_coverage hc ⟨by assumption,ht.2⟩
  · exact lower_coverage hc ⟨ht.1,by linarith⟩

def ForCells (P : ℝ → ℝ → Prop) : Prop :=
  ∀ (p t : ℝ), p ∈ Icc (53/100:ℝ) (107/200) → t ∈ Icc (0:ℝ) 1 →
    ∀ g ∈ strip t, ∀ a ∈ g.heights, ∀ b ∈ g.biases,
    |arcsin t-arc a| ≤ rad g.da → |2*p-1-rad b| ≤ rad g.dc → P p t

theorem from_cells {P : ℝ → ℝ → Prop} (h : ForCells P)
    {p t : ℝ} (hp : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1) : P p t := by
  obtain ⟨g,hg,a,ha,b,hb,e,f⟩ := coverage hp ht
  exact h p t hp ht g hg a ha b hb e f

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
