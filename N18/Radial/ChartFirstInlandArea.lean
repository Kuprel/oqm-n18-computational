import N18.Radial.ChartFirstInlandLedger
import N18.Radial.MosaicCoverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Area
open Mesh

def Span (a b : ℕ) (t : ℝ) := t ∈ Icc (rad a) (rad b) ∧ (t < rad b ∨ b = 1000000)

def Done (a b i j : ℕ) : Prop :=
  ∀ {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (201/400:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1),
    Span a b t → bias p ∈ Icc (rad i) (rad j) → Shape E → Offers.paid hp h.2 ht E

theorem lift {B : Chart.Series.Block} {s w d f : ℕ} (pass : valid B s w d f = true) :
    Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  intro p t E hp h ht r k he
  exact Inland.paid hp h ht pass ⟨r.1,k,r.2⟩ he

variable {a b c i j k : ℕ}

theorem across (h₁ : Done a b i j) (h₂ : Done a b j k) : Done a b i k := by
  intro p t E hp h ht r u he
  rcases le_total (bias p) (rad j) with e|e
  · exact h₁ hp h ht r ⟨u.1,e⟩ he
  · exact h₂ hp h ht r ⟨e,u.2⟩ he

theorem above (h₁ : Done a b i j) (h₂ : Done b c i j) : Done a c i j := by
  intro p t E hp h ht r u he
  rcases lt_or_ge t (rad b) with e|e
  · exact h₁ hp h ht ⟨⟨r.1.1,e.le⟩,Or.inl e⟩ u he
  · exact h₂ hp h ht ⟨⟨e,r.1.2⟩,r.2⟩ u he

theorem fullBias {p : ℝ} (h : p ∈ Icc (201/400:ℝ) (53/100)) :
    bias p ∈ Icc (rad 5000) (rad 60000) := by
  constructor <;> norm_num [bias,rad] <;> linarith only [h.1,h.2]

theorem close (aboveBias : Done 0 1000000 5000 60000)
    (belowBias : ∀ {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
      (ht : t ∈ Icc (0:ℝ) 1), p ≤ 201/400 → ∀ E, Shape E → Offers.paid hp hq ht E) :
    Offers.smallChecks := by
  intro p t hp hq ht E he
  rcases le_total p (201/400) with e|e
  · exact belowBias hp hq ht e E he
  exact aboveBias hp ⟨e,hq⟩ ht ⟨by simpa [rad] using ht,Or.inr rfl⟩ (fullBias ⟨e,hq⟩) he

end Chart.First.Inland.Area
end
end N18.Interpolation.LabelLaw.Ball
