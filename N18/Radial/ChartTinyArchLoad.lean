import N18.Radial.ChartTinyArchMerge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {p : Values} {P : Route}
    {A : Set Table}

theorem omitted_cover (h : Setup g Q.T) (ok : usable P = true) :
    Cover (fun _ => 0) (regular (omitted Q.T g P))
      (losses Native.table g (corridors P)) := by
  rw [losses,corridors_eq,List.flatMap_map]
  exact merge_cover (F := fun y => discard Q.T g y.b y.l y.u)
    (fun y hy => discard_cover (Q := Q) h (plots_ok ok hy).1 _ _)

theorem retained_full (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hp : Grounded p) (ha : Alone p)
    (hv : checkBlocks (retained Native.table r g p (corridors P)) = true) :
    Cover (due Q p) (regular (retainedSet Q.T g P))
      (retained Native.table r g p (corridors P)) := by
  rw [retained,corridors_eq,List.flatMap_map] at hv ⊢
  refine merge_cover (F := fun y => piece Q.T y.b (firstY g (directions y.b) y.l y.u) y.u) ?_
  intro y hy
  obtain ⟨hb,hl,hu⟩ := plots_ok ok hy
  exact retained_cover h k hb hp ha hl hu (fun b hm =>
    show 0 ≤ b.low ∧ b.low ≤ b.high from
    of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))

theorem retained_covered (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hp : Grounded p) (ha : Alone p)
    (hv : checkBlocks (retained Native.table r g p (corridors P)) = true) (hm : MeasurableSet A) :
    Covered (due Q p) (A \ omitted Q.T g P)
      (retained Native.table r g p (corridors P)) := by
  refine ⟨_,retained_full h k ok hp ha hv,?_⟩
  filter_upwards [ae_restrict_mem (hm.diff (omitted_meas Q.T g P)),
    ae_restrict_of_ae (plots_cover Q.T ok),ae_restrict_of_ae Mesh.almost] with x hx hp hR
  obtain ⟨y,hy,hx'⟩ := hp
  rcases piece_split (f := firstY g (directions y.b) y.l y.u) hx' with u|v
  · exact (hx.2 ⟨y,hy,u⟩).elim
  exact ⟨⟨y,hy,v⟩,hR⟩

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
