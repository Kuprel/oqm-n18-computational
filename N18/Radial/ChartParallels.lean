import N18.Radial.ChartUniform

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Real Mesh Bank Fixed.Circle

def mark (i : ℕ) : Fin 22 :=
  ![0,1,2,3,10,4,11,5,12,6,13,7,14,8] ⟨i%14,Nat.mod_lt _ (by decide)⟩

def z (i : ℕ) := (catalogue (mark i)).m

def angle (i : ℕ) := arcsin (z i)

def tick (i : ℕ) := alpha (mark i)

theorem tick_ok (i : ℕ) : captures (tick i) 1 (angle i) := alpha_ok (mark i)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ends : z 0 = 0 ∧ z 13 = 1 := by decide +kernel

theorem breaks : ∀ i : Fin 13,
    0 ≤ z i.val ∧ z i.val < z (i.val+1) ∧ z (i.val+1) ≤ 1 := by decide +kernel

theorem incline (i : Fin 13) : angle i.val < angle (i.val+1) := by
  have ⟨a,b,c⟩ := breaks i
  have a' : (0:ℝ) ≤ z i.val := by exact_mod_cast a
  have b' : (z i.val:ℝ) < z (i.val+1) := by exact_mod_cast b
  have c' : (z (i.val+1):ℝ) ≤ 1 := by exact_mod_cast c
  exact strictMonoOn_arcsin ⟨by linarith,b'.le.trans c'⟩ ⟨by linarith,c'⟩ b'

def parallels : Mesh.Axis 13 span where
  x := angle
  start := by rw [angle,ends.1,Rat.cast_zero,arcsin_zero]
  last := by rw [angle,ends.2,Rat.cast_one,arcsin_one]; rfl
  step := incline

theorem latitude (i : Fin 13) : Latitude (angle i.val) (angle (i.val+1)) :=
  parallels.band i

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
