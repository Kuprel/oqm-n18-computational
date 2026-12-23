import N18.Radial.ChartMidInner
import N18.Radial.ChartMidOuter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chord

variable {w p : Bool} {a b c d z i j : ℕ}

theorem Site.Check.weaken {s : Site} {η θ : ℝ} (h : s.Check a b η) (ht : θ ≤ η) :
    s.Check a b θ := by
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,fun q hq => ?_⟩
  obtain ⟨dual,k,m,F,g,loss,l,t,R,ε,δ,margin,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,
    h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := h q hq
  exact ⟨dual,k,m,F,g,loss,l,t,R,ε,δ,margin,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,
    h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,le_trans (add_le_add le_rfl ht) h₁₅⟩

theorem Site.Check.restrict {s : Site} {η : ℝ} (h : s.Check a b η)
    (l : a ≤ i) (r : j ≤ b) : s.Check i j η := by
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,fun q hq => h q ⟨le_trans ?_ hq.1,le_trans hq.2 ?_⟩⟩
  · unfold massAt
    gcongr
  · unfold massAt
    gcongr

theorem Run.empty : Run w p a b c d [] := by simp [Run]

theorem Run.next {ks : List ℕ} (h : Site.Check ⟨w,p,c,i⟩ a b (1/(d:ℝ)))
    (t : Run w p a b c d ks) : Run w p a b c d (i::ks) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|e
  · exact h
  · exact t v e

theorem Run.join {l r : List ℕ} (u : Run w p a b c d l)
    (v : Run w p a b c d r) : Run w p a b c d (l++r) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (u i) (v i)

theorem Rim.empty : Rim a b c z [] := by simp [Rim]

theorem Rim.next {ks : List PolePoint} (h : Site.Check ⟨false,true,c,i⟩ a b
    (1/200000 + ((z:ℝ)/1000000)^2 + ((j:ℝ)/1000000)^2))
    (t : Rim a b c z ks) : Rim a b c z ((i,j)::ks) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|e
  · exact h
  · exact t v e


end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
