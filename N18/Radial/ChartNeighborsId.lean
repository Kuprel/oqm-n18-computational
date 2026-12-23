import N18.Radial.ChartFraction

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Bank N18.Interpolation.LabelLaw.Ball.Offers

theorem distinct (s b : Bool) (i : Fin 13) : startId s b i ≠ nextId s b i := by
  have h := (room s b i).ne
  intro e
  exact h (by rw [low,high,e])

theorem lower_key (s b : Bool) (i : Fin 13) :
    let u := catalogue (startId s b i)
    (s,b) = (u.straight,u.positive) ∧ (u.m:ℝ) = low s b i ∧ (u.r:ℝ) = high s b i :=
  ⟨(pair_info s b i).1.symm,rfl,congrArg (Rat.cast : ℚ → ℝ) (pair_info s b i).2.2.2.2.1⟩

theorem upper_key (s b : Bool) (i : Fin 13) :
    let u := catalogue (nextId s b i)
    (s,b) = (u.straight,u.positive) ∧ (u.l:ℝ) = low s b i ∧ (u.m:ℝ) = high s b i :=
  ⟨(pair_info s b i).2.1.symm,congrArg (Rat.cast : ℚ → ℝ) (pair_info s b i).2.2.2.2.2.1,rfl⟩

theorem aliases (s b : Bool) (i : Fin 13) (j : Fin 22)
    (h : (s,b) = ((catalogue j).straight,(catalogue j).positive)) :
    (rising i (catalogue j).node = true ↔ j = nextId s b i) ∧
    (falling i (catalogue j).node = true ↔ j = startId s b i) := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact unique_info i j

theorem away (s b : Bool) (i : Fin 13) (j : Fin 22) (hl : j ≠ startId s b i)
    (hr : j ≠ nextId s b i) (h : (s,b) = ((catalogue j).straight,(catalogue j).positive)) :
    absent i (catalogue j).node = true := by
  have m := aliases s b i j h
  have k := all_known i j
  rw [known,Bool.or_eq_true,Bool.or_eq_true,m.1,m.2] at k
  exact k.resolve_left (not_or.mpr ⟨hr,hl⟩)

theorem hats (j : Fin 22) :
    Hats.Knots (catalogue j).l (catalogue j).m (catalogue j).r :=
  (catalogue j).node.knots (node_valid j)

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
