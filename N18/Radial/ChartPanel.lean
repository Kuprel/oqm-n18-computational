import N18.Radial.ChartSample

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh Box N18.Interpolation.LabelLaw.Ball.Offers

structure Panel where
  lo : ℝ
  hi : ℝ
  surface : ℝ → ℝ → Field

namespace Panel

def ratio (P : Panel) (x : ℝ) := blend x P.lo P.hi

def vertexRate (P : Panel) (j : Box.Pair) := P.ratio (Box.bit j.1)

def excess (P : Panel) (ps : List Patch) (x y : ℝ) := difference (P.ratio x) ps (P.surface x y)

theorem vertex_rate (P : Panel) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (Mix.pair hx hy).value P.vertexRate = P.ratio x := by
  rw [Mix.pair_value,Mesh.bilinear]
  simp only [vertexRate,Box.bit,Bool.false_eq_true,if_false,if_true,blend_repeat]
  simp [ratio,blend]

def UpperTest (P : Panel) (ps : List Patch) (l δ : ℝ) : Prop :=
  ∃ (I K : Type) (_instI : Fintype I) (_instK : Fintype K) (_dec : DecidableEq K)
    (G : Grid I K) (W w : K → ℝ) (ε t : ℝ) (S : List Node)
    (H : K → Slices) (m : Box.Pair → K → ℝ),
    t + ε ≤ l ∧ Grid.Data G W w ε S H ps ∧
    (∀ j, Over H w t δ (P.vertexRate j) ps (m j)) ∧
    (∀ i, Upper (Box.function G P.surface i) (Box.read G W m i))

def LowerTest (P : Panel) (ps : List Patch) (δ : ℝ) : Prop :=
  ∃ (I K : Type) (_instI : Fintype I) (_instK : Fintype K) (_dec : DecidableEq K)
    (G : Grid I K) (W w : K → ℝ) (ε : ℝ) (S : List Node)
    (H : K → Slices) (m : Box.Pair → K → ℝ),
    Grid.Data G W w ε S H ps ∧
    (∀ j, Under H w δ (P.vertexRate j) ps (m j)) ∧
    (∀ i, Lower (Box.function G (P.excess ps) i) (Box.read G W m i))

variable {E : Set Frame} {d : Table → ℝ} {ps : List Patch} {P : Panel}
    {x y l δ : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hr : P.ratio x ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1) (hf : Represents d (P.surface x y))

include hx hy hr hp hd ht hf
theorem UpperTest.holds (h : P.UpperTest ps l δ) (hs : NorthSize.q E ∈ Icc l δ) :
    meets (P.ratio x) ps d E := by
  obtain ⟨I,K,i,k,e,G,W,w,ε,t,S,H,m,hs₀,c,ha,hb⟩ := h
  have u := over_mix (Mix.pair hx hy) ha
  rw [P.vertex_rate] at u
  exact outside c hr hp hd ht hf u (upper_compare hx hy hb) ⟨hs₀.trans hs.1,hs.2⟩

theorem LowerTest.holds (hn : coupled (P.ratio x) ps (slices univ) = 1)
    (h : P.LowerTest ps δ) (hs : 1-δ ≤ NorthSize.q E) :
    meets (P.ratio x) ps d E := by
  obtain ⟨I,K,i,k,e,G,W,w,ε,S,H,m,c,ha,hb⟩ := h
  have u := under_mix (Mix.pair hx hy) ha
  rw [P.vertex_rate] at u
  exact dual c hr hp hd ht hf hn u (lower_compare hx hy hb) hs

end Panel
end Chart
end
end N18.Interpolation.LabelLaw.Ball
