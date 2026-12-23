import N18.Radial.ChartLabels

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Bank Fixed Fixed.Circle

theorem pair_info (s b : Bool) (i : Fin 13) :
    let l := startId s b i
    let r := nextId s b i
    let u := catalogue l
    let v := catalogue r
    (u.straight,u.positive)=(s,b) ∧ (v.straight,v.positive)=(s,b) ∧
      u.m ≤ z i.val ∧ z (i.val+1) ≤ v.m ∧ u.r = v.m ∧ v.l = u.m ∧
      0 < ((level r).sub (level l)).a :=
  of_decide_eq_true (pairs s b i)

theorem unique_info (i : Fin 13) (j : Fin 22) :
    let u := catalogue j
    (rising i u.node = true ↔ j = nextId u.straight u.positive i) ∧
    (falling i u.node = true ↔ j = startId u.straight u.positive i) :=
  of_decide_eq_true (unique_ids i j)

def low (s b : Bool) (i : Fin 13) := ((catalogue (startId s b i)).m:ℝ)
def high (s b : Bool) (i : Fin 13) := ((catalogue (nextId s b i)).m:ℝ)

theorem window (s b : Bool) (i : Fin 13) :
    low s b i ≤ (z i.val:ℝ) ∧ (z (i.val+1):ℝ) ≤ high s b i := by
  have h := pair_info s b i
  unfold low high
  exact ⟨Rat.cast_le.mpr h.2.2.1,Rat.cast_le.mpr h.2.2.2.1⟩

theorem room (s b : Bool) (i : Fin 13) : low s b i < high s b i :=
  lt_of_le_of_lt (window s b i).1 ((Rat.cast_lt.mpr (breaks i).2.1).trans_le (window s b i).2)

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
