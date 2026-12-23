import N18.Radial.ChartLatitudeScaleLoss

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


open N18.Radial.TinyNative.Delta.Vary

def removed (T : Tilt) (m : ℚ) (g : Base) (P : Route) :=
  merge (plots P) fun y => early T m g y.b y.l y.u

def charge (m : ℚ) (g : Base) (P : Route) :=
  TinyNative.Delta.totals ((plots P).map fun y => part m Native.table g (directions y.b) y.l y.u)

theorem removed_meas (T : Tilt) (m : ℚ) (g : Base) (P : Route) :
    MeasurableSet (removed T m g P) :=
  merge_meas (fun _ _ => (piece_meas ..).inter (Sector.area_meas ..))

theorem removed_other {T : Tilt} {m : ℚ} {g : Base} {P : Route} {x : Table}
    (hx : x ∈ removed T m g P) : ¬primary x := by
  obtain ⟨_,_,h⟩ := hx
  exact early_other h

variable {Q : Scenario} {g : Base} {m : ℚ} {P : Route}

theorem combined (h : Setup g Q.T) (ok : usable P = true) (i : Axis) :
    Major (regular (removed Q.T m g P)) (Cap.mid i) (Q.T.c * vector (charge m g P) i) := by
  let f := fun y : Plot => part m Native.table g (directions y.b) y.l y.u
  have g₀ : ∀ ys : List Plot, (ys.map fun y => Q.T.c*((f y).mass i:ℝ)).sum =
      Q.T.c*vector (TinyNative.Delta.totals (ys.map f)) i := by
    intro ys
    induction ys with
    | nil => simp [TinyNative.Delta.totals,vector_create]
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,total_cons,mul_add,ih]
  rw [charge,← g₀ (plots P)]
  refine Major.list (S:=fun y => regular (early Q.T m g y.b y.l y.u)) (plots P) ?_ ?_
  · intro y hy
    obtain ⟨hb,_,hl⟩ := plots_ok ok hy
    exact early_bound h hb hl i
  rintro x ⟨⟨y,hy,hx⟩,hR⟩
  exact ⟨y,hy,hx,hR⟩

end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
