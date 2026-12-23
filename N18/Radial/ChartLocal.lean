import N18.Radial.ChartDiagonal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Mesh Finset

def Upper (f : Point → ℝ) (m : Four → ℝ) :=
  ∃ K L M N, Diagonal f K L M N ∧ ∀ j, f (vertex j) + (K+L+M+N)/8 ≤ m j

def Lower (f : Point → ℝ) (m : Four → ℝ) :=
  Upper (-f) (-m) ∨ ∃ D δ, (∀ z ∈ cube Pair, δ ≤ f z) ∧ (∀ i, 0 ≤ D i) ∧
    Bent D f ∧ ∀ j, m j ≤ max δ (f (vertex j) - (∑ i, D i)/2)

variable {x y a b : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    {f : Point → ℝ} {m : Four → ℝ}

theorem Upper.bound (h : Upper f m) :
    f (make x y a b) ≤ (stencil hx hy ha hb).value m := by
  obtain ⟨K,L,M,N,hf,hm⟩ := h
  exact (diag hx hy ha hb hf).trans (Mix.mono _ hm)

theorem Lower.bound (h : Lower f m) :
    (stencil hx hy ha hb).value m ≤ f (make x y a b) := by
  rcases h with h|⟨D,δ,hδ,hd,hf,hm⟩
  · have u := h.bound hx hy ha hb
    simp only [Pi.neg_apply] at u
    have e : (stencil hx hy ha hb).value (-m) = - (stencil hx hy ha hb).value m :=
      Mix.neg _ _
    rwa [e,neg_le_neg_iff] at u
  · have u := Box.floor (stencil hx hy ha hb) vertex_mem hδ hd hf hm
    rw [center] at u
    exact u

theorem use_small {K L M N δ : ℝ} (hf : Diagonal (-f) K L M N)
    (hδ : ∀ j, δ ≤ f (vertex j) - (K+L+M+N)/8)
    (hm : ∀ j, m j ≤ max δ (f (vertex j) - (K+L+M+N)/8)) : Lower f m := by
  refine Or.inl ⟨K,L,M,N,hf,?_⟩
  intro j
  have h := hm j
  rw [max_eq_right (hδ j)] at h
  simp only [Pi.neg_apply]
  linarith only [h]

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
