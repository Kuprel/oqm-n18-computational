import N18.Radial.MeshCorners

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

def chooseSide (a b : ℝ) (i : Bool) := if i then b else a

theorem ends {a b : ℝ} (h : a < b) (i : Bool) :
    Ends a b (chooseSide a b i) (chooseSide a b (!i)) := by
  refine ⟨h,?_⟩
  cases i <;> simp [chooseSide]

theorem arm_sum {a b : ℝ} (h : a < b) (x : ℝ) : arm a b x = 1-arm b a x := by
  have h₁ := sub_ne_zero.mpr h.ne
  have h₂ := sub_ne_zero.mpr h.ne'
  unfold arm
  field_simp
  ring

theorem arm_blend {a b : ℝ} (h : a < b) (x : ℝ) : blend (arm b a x) a b = x := by
  have h₁ := sub_ne_zero.mpr h.ne
  unfold arm blend
  field_simp
  ring

namespace Tile
variable (p : Tile)
def node (i j : Bool) : Corner where
  box := p
  u := chooseSide p.a p.b i
  v := chooseSide p.a p.b (!i)
  w := chooseSide p.d p.e j
  y := chooseSide p.d p.e (!j)
  vertical := ends p.vert i
  horizontal := ends p.horiz j

def owns (R : Frame) :=
  Hats.height R ∈ Ioc (sin p.a) (sin p.b) ∧ longitude R ∈ Ioc p.d p.e

def α (R : Frame) := arm p.b p.a (latitude R)
def β (R : Frame) := arm p.e p.d (longitude R)

theorem inside {R : Frame} (h : p.owns R) :
    p.α R ∈ Icc (0:ℝ) 1 ∧ p.β R ∈ Icc (0:ℝ) 1 := by
  have h₀ : -(π/2) ≤ p.a := by linarith [p.lat.lo,pi_pos]
  have hm := arcsin_le_arcsin h.1.1.le
  have hn := arcsin_le_arcsin h.1.2
  rw [arcsin_sin h₀ (p.lat.ord.trans p.lat.hi)] at hm
  rw [arcsin_sin (h₀.trans p.lat.ord) p.lat.hi] at hn
  exact ⟨(ends p.vert true).range ⟨hm,hn⟩,(ends p.horiz true).range ⟨h.2.1.le,h.2.2⟩⟩

theorem outside {R : Frame} (h : ¬p.owns R) (i j : Bool) : (p.node i j).coeff R = 0 := by
  simp only [owns] at h
  simp only [node,Corner.coeff]
  by_cases hz : Hats.height R ∈ Ioc (sin p.a) (sin p.b)
  · rw [indicator_of_notMem (show longitude R ∉ Ioc p.d p.e from fun h' => h ⟨hz,h'⟩),mul_zero]
  · rw [indicator_of_notMem hz,zero_mul]

theorem local_sum {R : Frame} (h : p.owns R) (V : Bool → Bool → ℝ) :
    (∑ i, ∑ j, (p.node i j).coeff R * V i j) =
      bilinear (p.α R) (p.β R) (V false false) (V false true) (V true false) (V true true) := by
  simp only [Fintype.sum_bool,node,Corner.coeff,indicator_of_mem h.1,indicator_of_mem h.2,
    chooseSide,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,
    arm_sum p.vert,arm_sum p.horiz,α,β,latitude,bilinear,blend]
  ring
end Tile
end Mesh
end
end N18.Interpolation.LabelLaw.Ball
