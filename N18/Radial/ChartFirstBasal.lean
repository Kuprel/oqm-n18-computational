import N18.Radial.ChartFirstTangent
import N18.Radial.ChartResponse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Basal
open Real Mesh Mesh.Grid Phase Hats Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

def north0 (k : L.Sites) : Prop :=
  k.1 = (true,true) ∧ k.2.1.1.val = 0 ∧ k.2.1.2.val = 0

def hit (k : L.Sites) (q : Node) : Prop :=
  north0 L k ∧ Lattice.rising k.2.1.1 q = true ∧ q.l = 0

open scoped Classical

def term (k : L.Sites) (s b : Bool) (q : Node) (i : Slot) :=
  if hit L k q then (0:ℝ) else L.term k s b q i

def columns (k : L.Sites) : Slices :=
  fun s b q i => term L k s b q i * L.weight k

theorem term_range (k : L.Sites) (s b : Bool) (q : Node) (i : Slot) :
    term L k s b q i ∈ Icc 0 (L.term k s b q i) := by
  have h := L.term_pos k s b q i
  unfold term
  split
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

theorem sample_eq (v : L.Cells) (s b : Bool) (q : Node) (i : Slot) (u w : Bool) :
    L.grid.sample (fun k => columns L k s b q i) L.weight v u w =
      term L (L.location v u w) s b q i := by
  rw [Grid.sample,columns,mul_div_cancel_right₀ _ (L.weights.positive _).ne']
  rfl

theorem not_top (v : L.Cells) (q : Node) (w : Bool) :
    ¬hit L (L.location v true w) q := by
  intro h
  have e : v.2.1.2.val + 1 = 0 := h.1.2.2
  exact Nat.succ_ne_zero _ e

theorem south_edge {v : L.Cells} {q : Node} {u w : Bool}
    (h : hit L (L.location v u w) q) :
    (L.grid.tile v).a = 0 ∧ 2*sin (L.grid.tile v).b ≤ 1 := by
  have hi : v.2.1.1.val = 0 := h.1.2.1
  constructor
  · have hj : v.2.1.2.val = 0 := by
      cases u
      · exact h.1.2.2
      · exact (not_top L v q w h).elim
    change L.row v.2.1.1 v.2.1.2.val = 0
    rw [Layout.row,hj,Fixed.Circle.start,angle,hi,ends.1,Rat.cast_zero,arcsin_zero]
  · have e : 2*z 1 ≤ 1 := by decide +kernel
    have a : 2*(z 1:ℝ) ≤ 1 := by exact_mod_cast e
    have b := (L.tile_range v).2
    rw [hi] at b
    exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans a

theorem boost_at_top {v : L.Cells} {q : Node} (hz : q.l = 0) (hm : (0:ℝ) < q.m)
    (ha : (L.grid.tile v).a = 0) (hb : 2*sin (L.grid.tile v).b ≤ 1) :
    (L.grid.tile v).b/(q.m:ℝ) ≤ L.boost v.2.1.1 q (L.grid.tile v).b := by
  rw [Layout.boost,← L.tile_gap v,ha,hz,Rat.cast_zero,sub_zero,sub_zero,sub_zero]
  have h := (L.grid.tile v).lat
  have s := tangent (h.lo.trans h.ord) h.hi hb
  refine (div_le_div_of_nonneg_right s hm.le).trans_eq ?_
  ring

end Chart.First.Basal
end
end N18.Interpolation.LabelLaw.Ball
