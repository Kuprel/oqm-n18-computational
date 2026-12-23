import N18.Radial.ChartTinyArchRoad

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def merge (ys : List Plot) (F : Plot → Set Table) : Set Table :=
  {x | ∃ y ∈ ys, x ∈ F y}

theorem merge_cons (y : Plot) (ys : List Plot) (F : Plot → Set Table) :
    merge (y::ys) F = F y ∪ merge ys F := by
  ext x
  simp [merge,or_and_right,exists_or]

theorem merge_meas {ys : List Plot} {F : Plot → Set Table}
    (h : ∀ y ∈ ys, MeasurableSet (F y)) : MeasurableSet (merge ys F) := by
  induction ys with
  | nil => simp [merge]
  | cons y ys ih =>
    rw [merge_cons]
    exact MeasurableSet.union (h y (List.mem_cons_self ..))
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem merge_cover {ys : List Plot} {F : Plot → Set Table} {d : Table → ℝ}
    {bs : Plot → List Block} (h : ∀ y ∈ ys, Cover d (regular (F y)) (bs y)) :
    Cover d (regular (merge ys F)) (ys.flatMap bs) := by
  induction ys with
  | nil => exact Cover.nil (by simp [regular,merge])
  | cons y ys ih =>
    rw [List.flatMap_cons,merge_cons]
    refine ((h y (List.mem_cons_self ..)).union (ih (fun z hz =>
      h z (List.mem_cons_of_mem _ hz)))).restrict ?_
    rintro x ⟨hx,hR⟩
    exact hx.elim (fun h => Or.inl ⟨h,hR⟩) (fun h => Or.inr ⟨h,hR⟩)

def omitted (T : Tilt) (g : Base) (P : Route) :=
  merge (plots P) fun y => discard T g y.b y.l y.u

def retainedSet (T : Tilt) (g : Base) (P : Route) :=
  merge (plots P) fun y => piece T y.b (firstY g (directions y.b) y.l y.u) y.u

theorem omitted_meas (T : Tilt) (g : Base) (P : Route) :
    MeasurableSet (omitted T g P) := merge_meas (fun _ _ => piece_meas ..)

theorem omitted_partner {T : Tilt} {g : Base} {P : Route} {x : Table}
    (hx : x ∈ omitted T g P) : ¬ primary x := by
  obtain ⟨y,_,hy⟩ := hx
  exact discard_other hy

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
