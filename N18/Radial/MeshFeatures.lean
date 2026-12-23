import N18.Radial.MeshBounds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh.Grid
open Real Phase Hats N18.Interpolation.LabelLaw.Ball.Offers

variable {I K : Type} {G : Grid I K} {W w : K → ℝ} {ε : ℝ}

def FeatureTest (G : Grid I K) (W V : K → ℝ) (s b : Bool)
    (q : Node) (i : Slot) : Prop :=
  ∀ j, (G.kind j = (s,b) → (G.tile j).Controls q.l q.m q.r i (G.sample V W j)) ∧
    (G.kind j ≠ (s,b) → ∀ k l, 0 ≤ G.sample V W j k l)

theorem FeatureTest.valid {s b : Bool} {q : Node} (hq : q.valid = true)
    {i : Slot} {V : K → ℝ} (h : G.FeatureTest W V s b q i) :
    G.controls W V (fun x z => feature s b q i x ≤ z) := by
  intro j R hR hf
  simp only [feature,atNode,columnValue,Prod.mk.eta]
  split
  · next he =>
    have a := Tile.Controls.valid hf hR (q.knots hq) ((h j).1 he)
    rw [latitude_eq] at a
    exact a
  · next he => exact Tile.above hf ((h j).2 he)

open scoped Classical

def pad (S : List Node) (W : K → ℝ) (H : K → Slices) (k : K) : Slices :=
  fun s b q i => if q ∈ S then H k s b q i else W k

theorem pad_inside {S : List Node} {q : Node} (hq : q ∈ S)
    (W : K → ℝ) (H : K → Slices) (k : K) (s b : Bool) (i : Slot) :
    pad S W H k s b q i = H k s b q i := by
  rw [pad,if_pos hq]

variable [Fintype I] [Fintype K] [DecidableEq K]

theorem Valid.finite (C : G.Valid W) (hn : G.North W w ε)
    {S : List Node} {H : K → Slices}
    (hf : ∀ s b, ∀ q ∈ S, q.valid = true → ∀ i,
      G.FeatureTest W (fun j => H j s b q i) s b q i) :
    C.rule.Estimate (pad S W H) w ε := by
  apply C.estimate hn
  intro s b q hq i
  apply FeatureTest.valid hq
  by_cases he : q ∈ S
  · simp only [pad_inside he]
    exact hf s b q he hq i
  · intro j
    have one (k l : Bool) :
        G.sample (fun x => pad S W H x s b q i) W j k l = 1 := by
      rw [sample,pad,if_neg he,div_self (C.positive _).ne']
    constructor
    · intro _
      exact .inr (.inr (.inr fun k l => (one k l).ge))
    · intro _ k l
      exact zero_le_one.trans (one k l).ge

end Mesh.Grid
end
end N18.Interpolation.LabelLaw.Ball
