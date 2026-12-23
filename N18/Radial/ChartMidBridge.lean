import N18.Radial.ChartMidFieldChord
import N18.Radial.ChartMidSpan
import N18.Radial.ChartMidBeam

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real Mesh

theorem keeps {I : Span} {x y s : ℝ} (h : I.Holds x) (k : I.Holds y)
    (ht : s ∈ Icc (0:ℝ) 1) : I.Holds (blend s x y) := by
  refine ⟨?_,same_ceiling ht h.2 k.2⟩
  exact (show real I.low = blend s (real I.low) (real I.low) by unfold blend; ring).le.trans
    (blend_mono ht h.1 k.1)

def buffer : ℤ := 11000000000000

theorem aim_next (j : ℕ) :
    aim j ≤ aim (j+1) ∧ 1024*(aim (j+1)-aim j)^2/8 ≤ real buffer := by
  have e : aim (j+1) - aim j = π/4096 := by unfold aim; push_cast; ring
  refine ⟨sub_nonneg.mp (e.ge.trans' (by positivity)),?_⟩
  rw [e]
  have q : π/4096 ≤ (315/100:ℝ)/4096 := by linarith only [pi_lt_d2]
  have h := pow_le_pow_left₀ (by positivity) q 2
  norm_num [real,buffer,unit]
  linarith only [h]

theorem bridge {j n : ℕ} {x : ℝ} (h : x ∈ Icc (aim j) (aim (j+n))) (hn : 0 < n) :
    ∃ i, j ≤ i ∧ i+1 ≤ j+n ∧ x ∈ Icc (aim i) (aim (i+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hx : aim (j+n) ≤ x
    · exact ⟨j+n,by omega,by omega,hx,h.2⟩
    · exact (ih ⟨h.1,le_of_not_ge hx⟩ (by
        by_contra! he
        have e : j+n = j := by omega
        exact hx (e.symm ▸ h.1 : aim (j+n) ≤ x))).imp fun i hi =>
          ⟨hi.1,by have := hi.2.1; omega,hi.2.2⟩

theorem field_between {F : Cosine.Family} {s : Bool} {j n : ℕ} {I : Span} {x z : ℝ}
    (h : Cosine.Good F) (hz : |z| ≤ 1)
    (hx : x ∈ Icc (aim j) (aim (j+n))) (hn : 0 < n)
    (e : ∀ i, j ≤ i → i ≤ j+n → I.Holds (Cosine.field F s (aim i) z)) :
    (I.pad buffer).Holds (Cosine.field F s x z) := by
  obtain ⟨i,h₀,h₁,q⟩ := bridge hx hn
  obtain ⟨u,hu,rfl⟩ := Series.exists_blend q
  refine (keeps (e i h₀ (by omega)) (e (i+1) (by omega) h₁) hu).pad ?_
  rw [abs_sub_comm]
  exact (h.chord s (aim_next i).1 hu hz).trans (aim_next i).2

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
