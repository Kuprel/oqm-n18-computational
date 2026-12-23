import N18.Radial.ChartFirstSingle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


variable (L : Layout) (X : Base.Data L) (γ : ℕ) (extra : Bool) (depth : ℕ)
    (E : Set Table)

def allH (x : L.Cells) :=
  (Base.plane L (Base.read L X) (rad γ) x).moments (L.grid.tile x) x.1 E

def allRevenue (x : L.Cells) :=
  (Base.plane L (Base.read L X) (rad γ) x).revenue (L.grid.tile x) x.1 E

theorem coarse_features (D : Pooled.Pattern L.rows L.cols) :
    (∑ p : L.Sites, fun i : Axis => portions L D E p * L.response p i.1 i.2) =
      ∑ x : L.Cells, if divided D x then 0 else allH L X γ E x := by
  funext i
  simp only [Finset.sum_apply]
  rw [portions_sum L D E (fun p => L.response p i.1 i.2)]
  refine sum_congr rfl fun x _ => ?_
  cases e : divided D x
  · simp only [localVolume,e,Bool.false_eq_true,if_false,allH,Plane.moments,volume_eq]
    rfl
  · simp [localVolume,e]

theorem coarse_revenue :
    let Z := Base.prepare L X γ extra depth
    let D := Pooled.pattern Z
    (∑ p : L.Sites, portions L D E p * Fixed.real (best (spot Z p))) ≤
      ∑ x : L.Cells, if divided D x then 0 else allRevenue L X γ E x := by
  let Z := Base.prepare L X γ extra depth
  let D := Pooled.pattern Z
  change (∑ p : L.Sites, portions L D E p * Fixed.real (best (spot Z p))) ≤
      ∑ x : L.Cells, if divided D x then 0 else allRevenue L X γ E x
  rw [portions_sum L D E (fun p => Fixed.real (best (spot Z p)))]
  refine sum_le_sum fun x _ => ?_
  cases e : divided D x
  · have k : ((Z.quad x).cut Z.extra).isSome = false := (divided_ok Z x).symm.trans e
    simp only [localVolume,e,Bool.false_eq_true,if_false,allRevenue]
    apply Plane.collect _ _ _ _ (Z.quad x).signs
    intro u v
    rw [← corner_eq L Z x u v,← chosen_charge k]
    obtain ⟨i,j,_,h⟩ := Base.quad_ok L X γ extra depth x
    exact (h u v).lower (Z.quad x).signs
  · simp [localVolume,e]

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
