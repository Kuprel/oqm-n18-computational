import N18.Radial.ChartInnerSupport

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Real Chord Mesh Pay N18.Interpolation.LabelLaw.Ball.Offers


variable {X : Ball.Data} {T : Profile} {E : Set Table} {a b i k j : ℕ} {L : ℚ} {s t : Sweep}

theorem joint_sweep (hx : Box.Matches X T) (he : MeasurableSet E)
    (ha : a ≤ 1000000) (hb : b ≤ 1000000)
    (h : s.Covers (profiles X Records.high)) (f : t.Covers (profiles X Records.high))
    (hc : j ≤ 70000) (hf : Fits s false (3/50) a b i k L) (hg : Fits t false (3/50) a b k j L) :
    ∀ y ∈ Icc (angle a) (angle b),
      Support (fun c => Middle.row high (3/50) highPairs E T c y) L (rad i) (rad j) := by
  have l : -(1/2:ℝ) < rad i :=
    lt_of_lt_of_le (by norm_num : -(1/2:ℝ) < 0) (by unfold rad; positivity)
  have r : rad j < 1/2 := (rad_le hc).trans_lt (by norm_num [rad])
  refine for_biases hx Box.high_match (by norm_num) he ha hb l r ?_
  have u := bound_of h hf
  have v := bound_of f hg
  simp only [Rat.cast_div,Rat.cast_ofNat] at u v
  intro c y hj hr
  rcases le_total c (rad k) with hk|hk
  · exact u c y hj ⟨hr.1,hk⟩
  · exact v c y hj ⟨hk,hr.2⟩

theorem relax {g : ℝ → ℝ} {x y K R : ℝ} (h : Support g K x y) (e : K ≤ R) :
    Support g R x y := by
  intro u hu
  obtain ⟨f,d,w,hf,hx,hy,hc,hd⟩ := h u hu
  refine ⟨f,d,w,hf,hx,hy,hc,?_⟩
  intro v hv
  obtain ⟨p,q,r⟩ := hd v hv
  exact ⟨p,q,(neg_le_neg e).trans r⟩

structure Bends (g : ℝ → ℝ → ℝ) (a b : ℕ) : Prop where
  at₀ : Bounded (g 0) (28/5) a b
  at₁ : Bounded (g (3/200)) (9/2) a b
  at₂ : Bounded (g (3/100)) (18/5) a b
  at₃ : Bounded (g (9/200)) (29/10) a b
  at₄ : Bounded (g (3/50)) (271/100) a b
  low : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 8 0 (3/200)
  mid : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 7 (3/200) (3/100)
  upper : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) (32/5) (3/100) (9/200)
  edge : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) (61/10) (9/200) (3/50)
  first : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 8 0 (3/100)
  last : ∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) (131/20) (3/100) (3/50)

namespace Bends
variable {g : ℝ → ℝ → ℝ} {v : List ℕ}

theorem fine (h : Bends g a b) (u : FineNodes g (a::v)) : FineGrid g a b v := by
  obtain ⟨q,r,s,t,w⟩ := u
  exact ⟨q,r,s,t,w,h.at₀,h.at₁,h.at₂,h.at₃,h.at₄,h.low,h.mid,h.upper,h.edge⟩

theorem zero (h : Bends g a b) : Bounded (g 0) 6 a b := by
  intro l r hl hm hr
  exact relax (h.at₀ l r hl hm hr) (by norm_num)

theorem init (h : Bends g a b) (u : Nodes (g 0) (1/500) (a::v))
    (w : Nodes (g (3/100)) (1/500) (a::v)) : Initial g a b v :=
  ⟨u,w,h.zero,h.at₂,h.first⟩

theorem four (h : Bends g a b) (p : Nodes (g 0) (1/860) (a::v))
    (q : Nodes (g (3/200)) (1/950) (a::v)) (r : Nodes (g (3/100)) (1/1080) (a::v))
    (s : Nodes (g (9/200)) (1/1250) (a::v)) : InitialFour g a b v :=
  ⟨p,q,r,s,h.at₀,h.at₁,h.at₂,h.at₃,h.low,h.mid,h.upper⟩

end Bends

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
