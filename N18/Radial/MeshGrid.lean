import N18.Radial.MeshAssembly

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Finset N18.Interpolation.LabelLaw.Ball.Offers

structure Grid (I K : Type) where
  tile : I → Tile
  kind : I → Bool × Bool
  address : I → Bool → Bool → K

namespace Grid
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K] (G : Grid I K)

def corners : Corners (I × Bool × Bool) K where
  point s := (G.tile s.1).node s.2.1 s.2.2
  kind s := G.kind s.1
  index s := G.address s.1 s.2.1 s.2.2

def owns (x : Table) (i : I) :=
  (x.1.2,x.2) = G.kind i ∧ (G.tile i).owns x.1.1

def sample (V W : K → ℝ) (i : I) (j k : Bool) :=
  V (G.address i j k) / W (G.address i j k)

def localValue (V W : K → ℝ) (i : I) (R : Frame) :=
  bilinear ((G.tile i).α R) ((G.tile i).β R)
    (G.sample V W i false false) (G.sample V W i false true)
    (G.sample V W i true false) (G.sample V W i true true)

omit [Fintype I] [Fintype K] [DecidableEq K] in
theorem absent {x : Table} {i : I} (h : ¬ G.owns x i) (a b : Bool) :
    G.corners.basis (i,a,b) x = 0 := by
  simp only [Corners.basis,corners,columnValue,Prod.mk.eta]
  split
  · exact (G.tile i).outside (fun h' => h ⟨by assumption,h'⟩) a b
  · rfl

theorem evaluate {W : K → ℝ} (hw : ∀ k, 0 < W k) (hc : ∀ k, G.corners.capAt k ≤ W k)
    {x : Table} {i : I} (h : G.owns x i) (h' : ∀ j, G.owns x j → j=i)
    (V : K → ℝ) :
    (G.corners.combine W hw hc).evaluate V x = G.localValue V W i x.1.1 := by
  rw [G.corners.eval hw hc]
  simp only [Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp only [Corners.basis,corners,columnValue,Prod.mk.eta,if_pos h.1]
    exact (G.tile i).local_sum h.2 (G.sample V W i)
  · intro j _ hj
    have e : ¬G.owns x j := fun hj' => hj (h' j hj')
    simp only [G.absent e,zero_mul,sum_const_zero]
  · simp

end Grid
end Mesh
end
end N18.Interpolation.LabelLaw.Ball
