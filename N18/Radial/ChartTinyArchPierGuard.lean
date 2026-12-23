import N18.Radial.ChartTinyArchPierRetained

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Berth
open Arch.Skewed
open Arch.Directed

theorem windward {s : ℚ} {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {p : Arch.Directed.Pair} {P : Route} {A : Set Table} {v : Values}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true) (hp : p.check = true)
    (hv : checkBlocks (Berth.retained Native.table r g p (corridors P)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ omitted Q.T g P)
    (hg : ((corridors P).flatMap Corridor.parcels).all (Berth.guard s Native.table r g p v) = true)
    (ha : ∀ x ∈ A, net Q p x ≤ bill mark (vector v) x) :
    ∀ᵐ x ∂tableLaw.restrict A, sheltered s x := by
  rw [Berth.retained,corridors_eq,List.flatMap_map] at hv
  rw [corridors_eq] at hg
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (plots_cover Q.T ok),ae_restrict_of_ae Mesh.almost] with x hx hP hR
  obtain ⟨y,hy,hx'⟩ := hP
  obtain ⟨hb,hl,hu⟩ := plots_ok ok hy
  have test := List.all_eq_true.mp hg (parcel y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
  rw [Berth.guard,Bool.or_eq_true] at test
  rcases test with lt|eq
  · exact fixed_sign h hb hu ⟨hx',hR⟩ lt
  have g' := Berth.active_cover h k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))
  rcases piece_split (f := firstY g (directions y.b) y.l y.u) hx' with a|a
  · exact (sub x hx ⟨y,hy,a⟩).elim
  have gt := g'.trimmed v
  have e : sift (Berth.retainAt Native.table r g p (directions y.b) y.l y.u) v = [] :=
    List.isEmpty_iff.mp eq
  rw [e] at gt
  cases gt with
  | nil h => exact (h ⟨⟨a,hR⟩,ha x hx⟩).elim

end Berth
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
