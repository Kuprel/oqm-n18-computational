import N18.Radial.ChartTinyArchFjordRetain

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {p p' : Arch.Directed.Pair} {q : ℚ} {P : Route}
    {A : Set Table}

theorem active_full (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true)
    (hp : p.check = true)
    (hv : checkBlocks (Floe.retained Native.table r g p (corridors P)) = true) :
    Cover (Arch.Directed.net Q p') (regular (Floe.retainedSet Q.T g q P))
      (Floe.retained Native.table r g p (corridors P)) := by
  rw [Floe.retained,corridors_eq,List.flatMap_map] at hv ⊢
  refine merge_cover (F := fun y => active Q.T g q y.b y.l y.u) ?_
  intro y hy
  obtain ⟨hb,hl,hu⟩ := plots_ok ok hy
  exact active_cover (y := y) h d hd k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))

theorem split_point {y : Plot} {x : Table}
    (hx : x ∈ piece Q.T y.b (factor q (directions y.b)*y.l) (factor q (directions y.b)*y.u))
    (hr : x ∉ Floe.discard Q.T g q y.b y.l y.u) : x ∈ active Q.T g q y.b y.l y.u := by
  by_cases h : (directions y.b).north = true
  · simp only [active,splitY,if_pos h]
    exact hx
  simp only [active,factor,if_neg h] at hx ⊢
  exact (piece_split (f := q*splitY g (directions y.b) y.l y.u) hx).resolve_left hr

theorem active_covered (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true)
    (hp : p.check = true)
    (hv : checkBlocks (Floe.retained Native.table r g p (corridors P)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ Floe.omitted Q.T g q P) :
    Covered (Arch.Directed.net Q p') A
      (Floe.retained Native.table r g p (corridors P)) := by
  refine ⟨_,active_full h d hd k ok hp hv,?_⟩
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (Floe.plots_cover Q.T d.one ok),ae_restrict_of_ae Mesh.almost] with x hx hp hR
  obtain ⟨y,hy,hx'⟩ := hp
  exact ⟨⟨y,hy,split_point (Q := Q) (y := y) hx' (fun h => sub x hx ⟨y,hy,h⟩)⟩,hR⟩

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
