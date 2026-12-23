import N18.Radial.ChartFirstReset
import N18.Radial.ChartFirstBasalDeficit
import N18.Radial.ChartFirstMarked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Basal
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine

open scoped Classical
open Fast.Refine.Latitude.Basal

variable (L : Layout)

def response (k : L.Sites) (i : Axis) :=
  let a := catalogue i.1
  term L k a.straight a.positive a.node i.2

def plane (d : L.Sites → Bool → ℤ) (v : L.Cells) : Plane :=
  { Base.plane L d 0 v with h := fun i a b => response L (L.location v a b) i }

theorem sum_features (d : L.Sites → Bool → ℤ) (i : Axis) (x : Table) :
    (∑ v : L.Cells, value (L.grid.tile v) v.1 ((plane L d v).h i) x) =
    feature L i x := Base.sum_base L (fun k => response L k i) x

theorem sum_moments (d : L.Sites → Bool → ℤ) (E : Set Table) :
    (∑ v : L.Cells, (plane L d v).moments (L.grid.tile v) v.1 E) = selected L E := by
  funext i
  rw [Finset.sum_apply]
  simp only [Plane.moments]
  rw [← integral_finsetSum _ fun v _ => (value_int _ _ _).integrableOn]
  simp_rw [sum_features]
  rfl

theorem corner_eq (Z : Test L.rows L.cols) (v : L.Cells) (a b : Bool) :
    (quad Z v).corner a b =
      if north0 L (L.location v a b) then reset ((Z.quad v).corner a b)
      else (Z.quad v).corner a b := by
  simp only [quad,Quad.corner,north0,Layout.location,Layout.place]
  cases a <;> split <;>
    simp_all only [correct,Fast.save4_ok,Bool.false_eq_true,if_true,if_false,
      Fin.val_succ,Fin.val_castSucc,Nat.succ_ne_zero,and_false]
  all_goals
    split <;> grind

set_option maxRecDepth 8192 in
theorem upper_eq_zero (k : L.Sites) (i : Axis)
    (h : north0 L k) (e : i.1 = L.second k) : response L k i = 0 := by
  have hi : k.2.1.1 = 0 := Fin.ext h.2.1
  have hk : hit L k (catalogue i.1).node := by
    refine ⟨h,?_⟩
    rw [e,Layout.second,h.1,hi]
    decide +kernel
  simp only [response,term,if_pos hk]

theorem mark {s : Spot} {p : L.Sites} {u : Bool → ℝ} {z : ℝ}
    (h : Marked (L.first p) (L.second p) s (fun i => L.response p i.1 i.2) u z) :
    Marked (L.first p) (L.second p) (if north0 L p then reset s else s)
      (response L p) u z := by
  have g (i : Axis) : response L p i ∈ Icc 0 (L.response p i.1 i.2) :=
    term_range _ _ _ _ _ _
  split
  · next e =>
    refine ⟨h.first,h.second,fun i => (g i).1,?_,h.signed,h.fee⟩
    intro i
    by_cases f : i.1 = L.second p
    · have a := L.separate p
      simp only [upper_eq_zero L p i e f,axisWord,reset,h.first,h.second,f,Ne.symm a,
        if_false,if_true,Fixed.real_zero,le_refl]
    · refine (g i).2.trans ((h.features i).trans_eq ?_)
      simp only [axisWord,reset,h.second,if_neg f]
  · exact ⟨h.first,h.second,fun i => (g i).1,fun i => (g i).2.trans (h.features i),
      h.signed,h.fee⟩

theorem quad_ok (X : Base.Data L) (depth : ℕ) (v : L.Cells) :
    Aligned (quad (Base.prepare L X 0 false depth) v) (plane L (Base.read L X) v) := by
  let p := L.location v false false
  refine ⟨L.first p,L.second p,L.separate p,?_⟩
  intro a b
  unfold Marks
  rw [corner_eq]
  obtain ⟨h,j,k⟩ := Base.spot_ok L X 0 false depth v a b
  have f := Base.mark L X 0 h j k
  rw [show rad 0 = 0 by norm_num [rad]] at f
  exact mark L f

end Chart.First.Basal
end
end N18.Interpolation.LabelLaw.Ball
