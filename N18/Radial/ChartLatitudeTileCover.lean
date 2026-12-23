import N18.Radial.ChartLatitudeFluxTile

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

variable {D E : Rotation} {a b : ℝ}

theorem Stride.tiles (h : Stride D E a b) {x : Table}
    (hx : x ∈ Arch.regular (crosses D E)) :
    ∃ z ∈ Tile.all, x ∈ z.region D a b := by
  obtain ⟨⟨C,g,e,he,hg,hx,hl,hr⟩,hi⟩ := hx
  obtain ⟨j,hj⟩ : ∃ j, foldSign D x.1.1 = sign j := by
    rcases sq_eq_one_iff.mp (fold_sq D x.1.1) with f|f
    · exact ⟨true,f⟩
    exact ⟨false,f⟩
  let z : Tile := ⟨C,g,j⟩
  have f : flux C g e D x.1.1 = z.y D x.1.1 := by
    rw [flux,h.align_root he hl hr,ray_eq,hj]
    change _ = sign g * C.polarity * sign j * ((rect D x.1.1).1 - C.root)
    ring
  refine ⟨z,z.member hg,hx,hi,hj,?_,?_⟩
  · rw [← f]
    exact ⟨hl,h.coarse hr⟩
  have u := h.change_le hr
  rw [f,hj] at u
  exact u

theorem Stride.transit {K : Bank.Rates} {cost : Tile → Axis → ℝ}
    (h : Stride D E a b) (fee : ∀ z ∈ Tile.all, ∀ i,
      Major (z.region D a b) (Arch.Directed.billAt K i) (cost z i)) :
    Transit K D E (fun i => (Tile.all.map (fun z => cost z i)).sum) :=
  fun i => Major.list (S := fun z : Tile => z.region D a b) Tile.all
    (fun z hz => fee z hz i) (fun _ => h.tiles)

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
