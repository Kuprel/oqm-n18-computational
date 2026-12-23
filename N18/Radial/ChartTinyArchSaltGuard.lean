import N18.Radial.ChartTinyArchSaltTile

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Signed
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Floe Arch.Directed

theorem windward {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {p p' : Arch.Directed.Pair} {q : ℚ} {P : Route} {A : Set Table} {v : Values}
    (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true) (hp : p.check = true)
    (hv : checkBlocks (Floe.retained Native.table r g p (corridors P)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ Floe.omitted Q.T g q P)
    (hg : ((corridors P).flatMap Corridor.parcels).all (Signed.guard Native.table r g p v) = true)
    (ha : ∀ x ∈ A, net Q p' x ≤ bill mark (vector v) x) :
    ∀ᵐ x ∂tableLaw.restrict A, sheltered x := by
  rw [Floe.retained,corridors_eq,List.flatMap_map] at hv
  rw [corridors_eq] at hg
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (Floe.plots_cover Q.T d.one ok),ae_restrict_of_ae Mesh.almost] with x hx hP hR
  obtain ⟨y,hy,hx'⟩ := hP
  obtain ⟨hb,hl,hu⟩ := plots_ok ok hy
  have test := List.all_eq_true.mp hg (parcel y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
  rw [Signed.guard,Bool.or_eq_true] at test
  rcases test with lt|eq
  · exact Signed.fixed_tile (y := y) h d hb hl hu hx' hR lt
  have g' := Floe.active_cover (y := y) h d hd k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))
  have a := split_point (Q := Q) (g := g) (q := q) (y := y) hx' (fun h => sub x hx ⟨y,hy,h⟩)
  have gt := g'.trimmed v
  have e : sift (Floe.retainAt Native.table r g p (parcel y)) v = [] :=
    List.isEmpty_iff.mp eq
  rw [e] at gt
  cases gt with
  | nil h => exact (h ⟨⟨a,hR⟩,ha x hx⟩).elim

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
