import N18.Radial.ChartNeighbors

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

variable (L : Layout)

open Finset

def vicinity (k : L.Sites) : Finset (Bool × Bool) :=
  univ.filter fun f => L.active k f

theorem sum_orientations (k : L.Sites) (F : Bool × Bool → ℝ)
    (hf : ∀ v b d, L.location v b d = k →
      ((L.grid.tile v).node b d).limit = F (b,d)) :
    L.grid.corners.capAt k = ∑ f ∈ L.vicinity k, F f := by
  unfold Corners.capAt
  have m (p : L.Cells × Bool × Bool) :
      p ∈ L.grid.corners.fibre k ↔ L.location p.1 p.2.1 p.2.2 = k := by
    rw [Corners.fibre,Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have n (f : Bool × Bool) : f ∈ L.vicinity k ↔ L.active k f = true := by
    simp [vicinity]
  apply sum_bij (fun p _ => p.2)
  · intro p hp
    exact (n p.2).mpr ((L.image k _).mpr ⟨p.1,(m p).mp hp⟩)
  · rintro ⟨v,x⟩ hv ⟨w,y⟩ hw e
    change x=y at e
    subst y
    exact Prod.ext (L.unique (((m _).mp hv).trans ((m _).mp hw).symm)) rfl
  · intro f hf'
    obtain ⟨v,hv⟩ := (L.image k f).mp ((n f).mp hf')
    exact ⟨(v,f),(m _).mpr hv,rfl⟩
  · intro p hp
    exact hf _ _ _ ((m p).mp hp)

theorem masked (k : L.Sites) (f g : Bool → ℝ) :
    (∑ h ∈ L.vicinity k, f h.1 * g h.2) =
    (∑ b : Bool, if accepted k.2.1.2 b then f b else 0) *
    (∑ d : Bool, if accepted k.2.2 d then g d else 0) := by
  rw [vicinity,sum_filter,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  simp only [active,Bool.and_eq_true]
  split_ifs <;> simp_all

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball
