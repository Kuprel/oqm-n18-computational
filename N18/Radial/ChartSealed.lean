import N18.Radial.ChartHeights
import N18.Radial.ChartExactBaseWords
import N18.Radial.ChartExactHighWords
import N18.Radial.ChartExactWideWords

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed
open Bank Phase Mesh N18.Interpolation.LabelLaw.Ball.Offers

def gridRatio (c n : ℕ) := Interval.ratio c n

theorem grid_inner (c : ℕ) : (gridRatio c 60000).Holds (rad c / (3/50)) := by
  have a := Interval.ratio_ok c (show (0:ℤ) < 60000 by decide)
  rw [Int.cast_natCast,Int.cast_ofNat] at a
  rw [rad,show (c:ℝ)/1000000/(3/50)=(c:ℝ)/60000 by ring]
  exact a

theorem grid_outer (c : ℕ) : (gridRatio c 70000).Holds (rad c / (7/100)) := by
  have a := Interval.ratio_ok c (show (0:ℤ) < 70000 by decide)
  rw [Int.cast_natCast,Int.cast_ofNat] at a
  rw [rad,show (c:ℝ)/1000000/(7/100)=(c:ℝ)/70000 by ring]
  exact a

theorem high_matrix (c : ℕ) (i j : Bank.Axis) :
    Bank.both (rad c/(3/50)) highPairs i j ≤
      real (coefficients baseWords highWords (gridRatio c 60000) i j).b :=
  coefficients_ok baseWords_checked highWords_checked (grid_inner c) i j

theorem wide_matrix (c : ℕ) (i j : Bank.Axis) :
    Bank.both (rad c/(7/100)) outerPairs i j ≤
      real (coefficients baseWords wideWords (gridRatio c 70000) i j).b :=
  coefficients_ok baseWords_checked wideWords_checked (grid_outer c) i j

theorem high_amounts (c : ℕ) (i : Fin 22) :
    (amounts baseWords highWords (gridRatio c 60000) i).Holds
      (blend (rad c/(3/50)) (sumInc i lowPairs) (sumInc i highPairs)) :=
  amounts_ok baseWords_checked highWords_checked (grid_inner c) i

theorem wide_amounts (c : ℕ) (i : Fin 22) :
    (amounts baseWords wideWords (gridRatio c 70000) i).Holds
      (blend (rad c/(7/100)) (sumInc i lowPairs) (sumInc i outerPairs)) :=
  amounts_ok baseWords_checked wideWords_checked (grid_outer c) i

end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
