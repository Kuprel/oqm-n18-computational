import N18.Radial.ChartBudget

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

def resolution (s : ℕ) : ℚ := s/1000000

def epsilon (s : ℕ) : ℚ := (400/381)*(resolution s)^2/8

def quantize (s : ℕ) : ℤ := up (s*Fixed.Circle.scale) 1000000

def ratio (s : ℕ) : Interval := Interval.ratio s 1000000

theorem res_ok (s : ℕ) : (resolution s:ℝ) = Mesh.rad s := by
  simp [resolution,Mesh.rad]

theorem epsilon_ok (s : ℕ) : (epsilon s:ℝ) = Lattice.Layout.sizeError (Mesh.rad s) := by
  simp [epsilon,res_ok,Lattice.Layout.sizeError]

theorem quantize_ok (s : ℕ) : Mesh.rad s ≤ mass (quantize s) := by
  have h := le_up (s*Fixed.Circle.scale) (show (0:ℤ)<1000000 by decide)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at h
  rw [Mesh.rad,mass,div_le_div_iff₀ (by norm_num : (0:ℝ)<1000000) Fixed.Circle.scale_pos]
  exact h

theorem ratio_ok (s : ℕ) : (ratio s).Holds (Mesh.rad s) := by
  have h := Interval.ratio_ok s (by decide : (0:ℤ)<1000000)
  rwa [Int.cast_natCast,Int.cast_ofNat] at h

def fits (s l g : ℕ) (n : ℤ) :=
  decide ((n:ℚ)/((Fixed.unit:ℚ)*Fixed.Circle.scale) ≤
    1 + resolution g * (resolution l-epsilon s))

theorem fits_ok {s l g : ℕ} {n : ℤ} (h : fits s l g n = true) :
    convertUnits n ≤ 1 + Mesh.rad g * (Mesh.rad l-Lattice.Layout.sizeError (Mesh.rad s)) := by
  have k := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true h)
  push_cast at k
  rw [res_ok,res_ok,epsilon_ok] at k
  exact k

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
