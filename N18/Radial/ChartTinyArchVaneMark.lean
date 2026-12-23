import N18.Radial.ChartTinyArchVaneCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

abbrev cost := TinyNative.Delta.Directed.quote

theorem single {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) (l u : ℚ) (i : Axis) :
    Major (regular (discard T g B l u)) (billAt K i)
      (cost U i (Vane.loss Native.table g (directions B) l u) : ℝ) := by
  let f := firstY g (directions B) l u
  change Major (regular (piece T B l f)) _
    (cost U i (if l < f then [pane g B l f] else []) : ℝ)
  split
  · next hl =>
    simp only [cost,TinyNative.Delta.Directed.quote,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    exact (part_bound h hu hb hl i).restrict (piece_sub hl)
  next hl =>
    simp only [cost,TinyNative.Delta.Directed.quote,List.map_nil,List.sum_nil,Rat.cast_zero]
    exact Major.none (fun _ hx => (piece_mono (le_of_not_gt hl) hx).elim)

def discarded (g : Base) (P : Route) :=
  Vane.panels Native.table g ((corridors P).flatMap Corridor.parcels)

theorem merged {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {ys : List Plot} (good : ∀ y ∈ ys, y.b.good) (i : Axis) :
    Major (regular (merge ys (fun y => discard T g y.b y.l y.u))) (billAt K i)
      (cost U i (Vane.panels Native.table g (ys.map parcel)) : ℝ) := by
  induction ys with
  | nil =>
    simp only [cost,TinyNative.Delta.Directed.quote,List.map_nil,Vane.panels,
      List.flatMap_nil,List.sum_nil,Rat.cast_zero]
    exact Major.none (by simp [regular,merge])
  | cons y ys ih =>
    have e (a b : List Vane.Pane) : cost U i (a++b) = cost U i a + cost U i b := by
      simp [cost,TinyNative.Delta.Directed.quote]
    rw [List.map_cons,Vane.panels,List.flatMap_cons,e,Rat.cast_add,merge_cons]
    refine (single h hu (good y (List.mem_cons_self ..)) y.l y.u i).pair
      (ih (fun z hz => good z (List.mem_cons_of_mem _ hz))) ?_
    rintro x ⟨hx,hR⟩
    exact hx.elim (fun q => Or.inl ⟨q,hR⟩) (fun q => Or.inr ⟨q,hR⟩)

theorem discarded_bound {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates} {P : Route}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j) (ok : usable P = true) (i : Axis) :
    Major (regular (omitted T g P)) (billAt K i)
      (cost U i (discarded g P) : ℝ) := by
  rw [discarded,corridors_eq]
  exact merged h hu (fun _ hy => (plots_ok ok hy).1) i

end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
