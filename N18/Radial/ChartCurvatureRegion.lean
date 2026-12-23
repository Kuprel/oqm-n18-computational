import N18.Radial.ChartCurvatureBlocks

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Chord Real Mesh N18.Interpolation.LabelLaw.Ball.Offers


open Series (Cell Block Range)
open Fixed.Series (edge_value)

def inside (B : Block) (p : Bool) (a b i j : ℕ) : Bool :=
  decide (B.polar = p ∧ a ≤ 1000000 ∧ b ≤ 1000000 ∧ j ≤ 70000) &&
    (B.t₀ :: B.ts).all (fun t => decide (a ≤ t ∧ t ≤ b)) &&
    (B.c₀ :: B.cs).all (fun c => decide (i ≤ c ∧ c ≤ j))

theorem rad_le {i j : ℕ} (h : i ≤ j) : rad i ≤ rad j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem angle_le {i j : ℕ} (h : i ≤ j) : angle i ≤ angle j :=
  arcsin_le_arcsin (rad_le h)

variable {B : Block} {p : Bool} {a b i j : ℕ} {T : Profile} {d K L : ℝ}
  {X Y : Ball.Data}

def forRegion (B : Block) (p : Bool) (a b i j : ℕ) (X Y : Ball.Data) (d K L : ℝ) :=
  inside B p a b i j = true ∧
  (∀ c y : ℝ, |c| < 1 → c ∈ Icc (rad i) (rad j) →
    sin y ∈ Icc (rad a) (rad b) → 0 ≤ cos y →
      bill (profiles X Y) false d c y ≤ K) ∧
  (∀ c ∈ B.c₀::B.cs, ∀ y : ℝ, sin y ∈ Icc (rad a) (rad b) → 0 ≤ cos y →
      bill (profiles X Y) true d (rad c) y ≤ L)

theorem forRegion.envelope (q : forRegion B p a b i j X Y d K L)
    (hx : Box.Matches X (startProfile p)) (hy : Box.Matches Y T) (hd : d ≠ 0)
    (hk : 0 ≤ K) (hl : 0 ≤ L) : Envelope B T d K L := by
  obtain ⟨hs,hc,ht⟩ := q
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  obtain ⟨⟨⟨rfl,ha,hb,hj⟩,hs⟩,hw⟩ := hs
  have space {u : Cell} (hu : Range u B) :
      angle a ≤ angle u.tilt.1 ∧ angle u.tilt.2 ≤ angle b :=
    ⟨angle_le (hs _ (Batch.end_mem hu.2.2.1 false)).1,
      angle_le (hs _ (Batch.end_mem hu.2.2.1 true)).2⟩
  have hj' : rad j < 1/2 := (rad_le hj).trans_lt (by norm_num [rad])
  refine ⟨⟨hk,hl⟩,?_,?_⟩
  · intro ps E hE u hu y hy'
    have h₁ := rad_le (hw _ (Batch.end_mem hu.2.1 false)).1
    have h₂ := rad_le (hw _ (Batch.end_mem hu.2.1 true)).2
    have n : -(1/2:ℝ) < rad i := lt_of_lt_of_le (by norm_num : -(1/2:ℝ) < 0)
      (by unfold rad; positivity)
    refine for_biases hx hy hd hE ha hb (n.trans_le h₁) (h₂.trans_lt hj') ?_ y
      ⟨(space hu).1.trans hy'.1,hy'.2.trans (space hu).2⟩
    intro c y hc' hr
    exact hc c y hc' ⟨h₁.trans hr.1,hr.2.trans h₂⟩
  · intro ps E hE u hu c h
    have f : |rad c| < 1 := by
      rw [abs_of_nonneg (by unfold rad; positivity : 0 ≤ rad c)]
      exact ((rad_le (hw c h).2).trans_lt hj').trans (by norm_num)
    exact for_angles hx hy hd hE ha hb f (ht c h) _ _
      (space hu).1 (sub_nonneg.mp hu.2.2.2.2.1) (space hu).2

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
