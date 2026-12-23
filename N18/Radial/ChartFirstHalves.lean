import N18.Radial.ChartFirstPlane

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Real Mesh Finset Bank Pay Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


def lowerEnd (s : Bool) (a b : ℝ) := if s then (a+b)/2 else a

def upperEnd (s : Bool) (a b : ℝ) := if s then b else (a+b)/2

theorem split_interval (s : Bool) {a b : ℝ} (hab : a < b) :
    a ≤ lowerEnd s a b ∧ lowerEnd s a b < upperEnd s a b ∧ upperEnd s a b ≤ b := by
  cases s <;> simp only [lowerEnd,upperEnd,Bool.false_eq_true,if_false,if_true] <;>
    exact ⟨by linarith,by linarith,by linarith⟩

def half (T : Tile) (along s : Bool) : Tile :=
  if along then
    let h := split_interval s T.vert
    ⟨lowerEnd s T.a T.b,upperEnd s T.a T.b,T.d,T.e,
      ⟨T.lat.lo.trans h.1,h.2.1.le,h.2.2.trans T.lat.hi⟩,
      T.lon₀,T.lon₁,h.2.1,T.horiz⟩
  else
    let h := split_interval s T.horiz
    ⟨T.a,T.b,lowerEnd s T.d T.e,upperEnd s T.d T.e,T.lat,T.lon₀.trans h.1,h.2.2.trans T.lon₁,
      T.vert,h.2.1⟩

def midpointSample (s u : Bool) (x y : ℝ) :=
  if u = s then (if s then y else x) else (x+y)/2

def halfSample (f : Corners) (along s : Bool) : Corners := fun u v =>
  if along then midpointSample s u (f false v) (f true v)
  else midpointSample s v (f u false) (f u true)

theorem arm_half (s : Bool) {a b : ℝ} (h : a < b) (x : ℝ) :
    arm b a x =
      (arm (upperEnd s a b) (lowerEnd s a b) x + (if s then 1 else 0))/2 := by
  have e := arm_blend (split_interval s h).2.1 x
  have g := arm_blend h x
  generalize arm (upperEnd s a b) (lowerEnd s a b) x = z at *
  generalize arm b a x = w at *
  apply mul_right_cancel₀ (sub_pos.mpr h).ne'
  cases s <;> simp only [blend,lowerEnd,upperEnd,Bool.false_eq_true,if_false,if_true] at * <;>
    linarith only [e,g]

theorem local_half (T : Tile) (along s : Bool) (f : Corners) (R : Frame) :
    T.value f R = (half T along s).value (halfSample f along s) R := by
  cases along
  · rw [Tile.value,Tile.β,arm_half s T.horiz]
    cases s <;>
      simp only [Tile.value,Tile.α,Tile.β,halfSample,midpointSample,half,lowerEnd,upperEnd,
        Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,bilinear,blend] <;> ring
  · rw [Tile.value,Tile.α,arm_half s T.vert]
    cases s <;>
      simp only [Tile.value,Tile.α,Tile.β,halfSample,midpointSample,half,lowerEnd,upperEnd,
        Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,bilinear,blend] <;> ring

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
