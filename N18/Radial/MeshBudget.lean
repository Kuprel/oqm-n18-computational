import N18.Radial.MeshFinite

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh.Grid
open N18.Interpolation.LabelLaw.Ball.Offers Ranked

variable {K I L R : Type} [Fintype K] [Fintype I] [DecidableEq K]
    [Fintype L] [Fintype R] [LinearOrder R]

structure Data (G : Grid I K) (W w : K → ℝ) (ε : ℝ) (S : List Node)
    (H : K → Slices) (ps : List Patch) : Prop where
  weights : G.Valid W
  north : G.North W w ε
  first : support S lowPairs
  second : support S ps
  values : ∀ s b, ∀ q ∈ S, q.valid = true → ∀ i,
      G.FeatureTest W (fun j => H j s b q i) s b q i

def Tickets {P : K × K → ℝ} {w : K → ℝ} (F : Factors L P w) (a : K → Split R)
    (D : R → L → ℝ) (z : L → ℝ) (δ : ℝ) :=
  (∀ k l, (∑ j, F.H j l * (a j).weights k) ≤ D k l) ∧
    ∀ l, F.limit δ l ≤ z l

def Budget (P : K × K → ℝ) (w : K → ℝ) (δ : ℝ) (a : K → Split R)
    (D : R → L → ℝ) (z : L → ℝ) (T : (K → ℝ) → Prop) :=
  ∃ F : Factors L P w, Tickets F a D z δ ∧ T (F.cost (F.prices D z) a)

def Ceiling (P : K × K → ℝ) (w : K → ℝ) (δ : ℝ) (a : K → Split R)
    (D : R → L → ℝ) (z : L → ℝ) (v : R → L → ℝ) (m : K → ℝ) :=
  ∃ F : Factors L P w, Tickets F a D z δ ∧
    (∀ k l, F.prices D z k l ≤ v k l) ∧ (∀ i, F.cost v a i ≤ m i)

namespace Data

variable {G : Grid I K} {W w m : K → ℝ} {t ε r δ γ : ℝ} {S : List Node}
    {H : K → Slices} {ps : List Patch} (C : Data G W w ε S H ps)
    {d : Table → ℝ} {a : K → Split R} {D : R → L → ℝ} {z : L → ℝ}
    {v : R → L → ℝ} {E : Set Frame}

include C
theorem direct (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hd : Integrable d tableLaw) (hm : G.controls W m (fun x u => u ≤ d x))
    (hg : 0 ≤ γ) (h : Budget (contribution H r ps) w δ a D z (fun B =>
      (∑ i, max 0 (B i + γ*w i - m i)) ≤ γ*t))
    (hs : NorthSize.q E ∈ Icc (t+ε) δ) : meets r ps d E := by
  rw [← pad_eq C.first C.second W] at h
  obtain ⟨F,hc,hb⟩ := h
  exact (C.weights.finite C.north C.values).direct F hr hp hd (C.weights.apply hm)
    ⟨hc.1,hc.2⟩ hg hb hs

theorem outside (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1)
    (hm : G.controls W m (fun x u => d x ≤ u)) (hv : ∀ i, 0 ≤ m i)
    (hg : 0 ≤ γ) (h : Budget (contribution H r ps) w δ a D z (fun B =>
      (∑ i, max (m i) (B i + γ*w i)) ≤ 1 + γ*t))
    (hs : NorthSize.q E ∈ Icc (t+ε) δ) : meets r ps d E := by
  rw [← pad_eq C.first C.second W] at h
  obtain ⟨F,hc,hb⟩ := h
  exact (C.weights.finite C.north C.values).outside F hr hp hd ht (C.weights.apply hm)
    hv ⟨hc.1,hc.2⟩ hg hb hs

theorem dual (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hn : coupled r ps (slices univ) = 1)
    (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1)
    (hm : G.controls W m (fun x u => u ≤ N18.Interpolation.LabelLaw.Ball.Offers.slack r ps d x))
    (h : Ceiling (contribution H r ps) w δ a D z v m)
    (hs : 1-δ ≤ NorthSize.q E) : meets r ps d E := by
  rw [← pad_eq C.first C.second W] at h
  obtain ⟨F,hc,hq,pay⟩ := h
  exact (C.weights.finite C.north C.values).dual F hr hp hn hd ht
    (C.weights.apply hm) ⟨hc.1,hc.2⟩ hq pay hs

end Data
end Mesh.Grid
end
end N18.Interpolation.LabelLaw.Ball
