import N18.Radial.ChartStencil

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Mesh

def Square (g : ℝ → ℝ → ℝ) (K L : ℝ) :=
  (∀ u ∈ Icc (0:ℝ) 1, Chord.Support (fun t => g t u) K 0 1) ∧
   ∀ j, Chord.Support (g (bit j)) L 0 1

variable {x y a b K L M N : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)

theorem chord_one {g : ℝ → ℝ} (hk : 0 ≤ K) (h : Chord.Support g K 0 1) :
    g x ≤ (Mix.step hx).value (fun j => g (bit j) + K/8) := by
  rw [Mix.shift,Mix.step_value]
  simpa [bit,blend] using chord h hk zero_le_one hx

theorem square {g : ℝ → ℝ → ℝ} (hk : 0 ≤ K) (hl : 0 ≤ L) (h : Square g K L) :
    g x y ≤ (Mix.pair hx hy).value (fun j => g (bit j.1) (bit j.2) + (K+L)/8) := by
  rw [Mix.pair,Mix.prod_value]
  refine (chord_one hx hk (h.1 y hy)).trans ((Mix.step hx).mono ?_)
  intro j
  rw [Mix.shift]
  have u := chord_one hy hl (h.2 j)
  rw [Mix.shift] at u
  linarith only [u]

structure Diagonal (f : Point → ℝ) (K L M N : ℝ) : Prop where
  nn : 0 ≤ K ∧ 0 ≤ L ∧ 0 ≤ M ∧ 0 ≤ N
  first : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, Square (fun x y => f (make x y a b)) K L
  second : ∀ i j, Square (fun a b => f (make (bit i) (bit j) a b)) M N

theorem diag {f : Point → ℝ} (h : Diagonal f K L M N) :
    f (make x y a b) ≤ (stencil hx hy ha hb).value (fun j => f (vertex j) + (K+L+M+N)/8) := by
  obtain ⟨hk,hl,hm,hn⟩ := h.nn
  rw [stencil,Mix.prod_value]
  refine (square hx hy hk hl (h.first a ha b hb)).trans ((Mix.pair hx hy).mono ?_)
  intro j
  rw [Mix.shift]
  have u := square ha hb hm hn (h.second j.1 j.2)
  rw [Mix.shift] at u
  simp only [vertex]
  linarith only [u]

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
