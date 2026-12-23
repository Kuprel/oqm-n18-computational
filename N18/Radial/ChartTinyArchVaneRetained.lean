import N18.Radial.ChartTinyArchVaneRetain

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed
variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {p : Pair} {P : Route}
    {A : Set Table}

theorem retained_full (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hp : p.check = true)
    (hv : checkBlocks (TinyNative.Delta.Directed.retained Native.table r g p (corridors P)) = true) :
    Cover (net Q p) (regular (retainedSet Q.T g P))
      (TinyNative.Delta.Directed.retained Native.table r g p (corridors P)) := by
  rw [TinyNative.Delta.Directed.retained,corridors_eq,List.flatMap_map] at hv ⊢
  refine merge_cover (F := fun y => piece Q.T y.b (firstY g (directions y.b) y.l y.u) y.u) ?_
  intro y hy
  obtain ⟨hb,hl,hu⟩ := plots_ok ok hy
  exact retained_cover h k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))

theorem retained_covered (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hp : p.check = true)
    (hv : checkBlocks (TinyNative.Delta.Directed.retained Native.table r g p (corridors P)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ omitted Q.T g P) :
    Covered (net Q p) A
      (TinyNative.Delta.Directed.retained Native.table r g p (corridors P)) := by
  refine ⟨_,retained_full h k ok hp hv,?_⟩
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (plots_cover Q.T ok),ae_restrict_of_ae Mesh.almost] with x hx hp hR
  obtain ⟨y,hy,hx'⟩ := hp
  rcases piece_split (f := firstY g (directions y.b) y.l y.u) hx' with u|v
  · exact (sub x hx ⟨y,hy,u⟩).elim
  exact ⟨⟨y,hy,v⟩,hR⟩


end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
