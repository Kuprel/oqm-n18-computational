import N18.Radial.ChartFirstSpot
import N18.Radial.ChartFirstLeaf
import N18.Radial.ChartFirstSpacing

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Pay Fixed Fast.Refine


variable {i j : Fin 22} {p q : Spot}

theorem mean_bounds (x y : ℤ) : real ((x+y)/2) ≤ (real x + real y)/2 ∧
    (real x + real y)/2 ≤ real (Spot.mean x y) := by
  have h : Interval.Holds ⟨x+y,x+y⟩ (real (x+y)) := ⟨le_rfl,le_rfl⟩
  rw [← real_add]
  exact h.half

theorem component_mean (h : p.data.first = q.data.first)
    (g : p.data.second = q.data.second) (k : Axis) :
    axisWord (p.midpoint q).data k = Spot.mean (axisWord p.data k) (axisWord q.data k) := by
  simp only [axisWord,Spot.midpoint,Spot.average,Fast.keep6_ok,h,g]
  split_ifs <;> rfl

structure Marked (i j : Fin 22) (p : Spot) (H : Axis → ℝ) (u : Bool → ℝ) (z : ℝ) : Prop where
  first : p.data.first = i
  second : p.data.second = j
  nn : ∀ k, 0 ≤ H k
  features : ∀ k, H k ≤ real (axisWord p.data k)
  signed : ∀ b, real (p.signed.get b) ≤ u b
  fee : z ≤ real p.fee

variable {H J : Axis → ℝ} {u v : Bool → ℝ} {z w : ℝ}

theorem Marked.midpoint (hp : Marked i j p H u z) (hq : Marked i j q J v w) :
    Marked i j (p.midpoint q) (fun k => (H k+J k)/2) (fun b => (u b+v b)/2) ((z+w)/2) := by
  refine ⟨hp.first,hp.second,fun k => div_nonneg (add_nonneg (hp.nn k) (hq.nn k)) (by norm_num),
    ?_,?_,?_⟩
  · intro k
    rw [component_mean (hp.first.trans hq.first.symm) (hp.second.trans hq.second.symm)]
    exact (div_le_div_of_nonneg_right (add_le_add (hp.features k) (hq.features k)) (by norm_num))
      |>.trans (mean_bounds _ _).2
  · intro b
    simp only [Spot.midpoint,Fast.save2_ok]
    exact (mean_bounds _ _).1.trans
      (div_le_div_of_nonneg_right (add_le_add (hp.signed b) (hq.signed b)) (by norm_num))
  · exact le_trans
      (div_le_div_of_nonneg_right (add_le_add hp.fee hq.fee) (by norm_num)) (mean_bounds _ _).2

theorem Marked.encloses (hp : Marked i j p H u z) (e : i ≠ j) (W : Spacing) (s : Bool) :
    Encloses (p.weight (W.weight s)) H :=
  ⟨by change p.data.first ≠ p.data.second; rwa [hp.first,hp.second],
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),hp.nn,hp.features⟩

theorem Marked.lower (hp : Marked i j p H u z) (s : Bool → Bool) :
    real (p.charge s) ≤ (if s false then u false else 0) + (if s true then u true else 0) - z := by
  rw [Spot.charge,real_sub,real_add]
  refine sub_le_sub (add_le_add ?_ ?_) hp.fee
  · split
    · exact hp.signed false
    · exact real_zero.le
  · split
    · exact hp.signed true
    · exact real_zero.le

def Marks (i j : Fin 22) (Q : Quad) (P : Plane) (a b : Bool) :=
  Marked i j (Q.corner a b) (fun k => P.h k a b) (fun k => P.v k a b) (P.q a b)

def Aligned (Q : Quad) (P : Plane) :=
  ∃ i j, i ≠ j ∧ ∀ a b, Marks i j Q P a b

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
