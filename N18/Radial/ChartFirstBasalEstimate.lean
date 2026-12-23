import N18.Radial.ChartFirstBasal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Basal
open Real Mesh Mesh.Grid Phase Hats Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

theorem controls (s b : Bool) (q : Node) (hq : q.valid = true) (hmem : q ∈ Lattice.list)
    (i : Slot) :
    L.grid.controls L.weight (fun k => columns L k s b q i)
      (fun x z => Offers.feature s b q i x ≤ z) := by
  intro v R hR hf
  by_cases ht : ∃ u w, hit L (L.location v u w) q
  · obtain ⟨u,w,hu⟩ := ht
    simp only [Offers.feature,atNode,columnValue,Prod.mk.eta]
    split
    · next he =>
      have e : Lattice.rising v.2.1.1 q = true := hu.2.1
      have z : (q.l:ℝ) = 0 := by rw [hu.2.2,Rat.cast_zero]
      obtain ⟨a,_,c⟩ := of_decide_eq_true e
      have m : (0:ℝ) < q.m := by rw [← z]; exact_mod_cast a
      have f : sin (L.grid.tile v).b ≤ q.m := (L.tile_range v).2.trans (by exact_mod_cast c)
      have ⟨ha,hb⟩ := south_edge L hu
      have g := q.knots hq
      rw [z] at g
      have d := at_base (V:=L.grid.sample (fun k => columns L k s b q i) L.weight v)
        hf hR g m ha f (i:=i) (by
          intro j k
          cases j
          · rw [Tile.capAt,chooseSide,if_neg (by decide),zero_mul,sample_eq]
            exact (term_range _ _ _ _ _ _).1
          · rw [sample_eq,term,if_neg (not_top L v q k),← L.sample]
            apply L.cap_value he
            rw [Layout.slope,if_pos e]
            exact (boost_at_top L hu.2.2 m ha hb).trans (le_max_right _ _))
      rw [latitude_eq] at d
      rw [← z] at d
      exact d
    · exact Tile.above hf fun j k => by
        rw [sample_eq]
        exact (term_range _ _ _ _ _ _).1
  · have h := FeatureTest.valid hq (L.feature s b q hmem i) v R hR hf
    have he : L.grid.sample (fun k => columns L k s b q i) L.weight v =
        L.grid.sample (fun k => L.columns k s b q i) L.weight v := by
      funext u w
      rw [sample_eq,term,if_neg (fun t => ht ⟨u,w,t⟩),L.sample]
    unfold localValue
    rw [he]
    exact h

open scoped Classical

theorem estimate {δ : ℝ} (hd : ∀ i, L.dy i ≤ δ) :
    L.weights.rule.Estimate (pad Lattice.list L.weight (columns L)) L.payload (Layout.sizeError δ) := by
  apply L.weights.estimate (L.north hd)
  intro s b q hq i
  by_cases he : q ∈ Lattice.list
  · simp only [pad_inside he]
    exact controls L s b q hq he i
  · apply FeatureTest.valid hq
    intro v
    have one (k l : Bool) :
        L.grid.sample (fun x => pad Lattice.list L.weight (columns L) x s b q i) L.weight v k l = 1 := by
      rw [Grid.sample,pad,if_neg he,div_self (L.weights.positive _).ne']
    constructor
    · intro _
      exact .inr (.inr (.inr fun k l => (one k l).ge))
    · intro _ k l
      exact zero_le_one.trans (one k l).ge

end Chart.First.Basal
end
end N18.Interpolation.LabelLaw.Ball
