import N18.Radial.MeshAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

abbrev Zone (n m : ℕ) := (Bool × Bool) × Fin n × Fin m

variable {n m : ℕ} {K : Type} (A : Axis n span) (B : Axis m π)

def tileAt (i : Fin n) (j : Fin m) : Tile where
  a := A.x i.val
  b := A.x (i.val+1)
  d := B.x j.val
  e := B.x (j.val+1)
  lat := A.band i
  lon₀ := B.low j
  lon₁ := B.high j
  vert := A.step i
  horiz := B.step j

variable (address : Zone n m → Bool → Bool → K)

def tiled : Grid (Zone n m) K where
  kind x := x.1
  tile x := tileAt A B x.2.1 x.2.2
  address := address

theorem tiled_partition : (tiled A B address).partition := by
  intro z φ hz hφ ab
  obtain ⟨i,hi,iu⟩ := A.meridian hz
  obtain ⟨j,hj,ju⟩ := B.side hφ
  refine ⟨(ab,i,j),⟨rfl,hi,hj⟩,?_⟩
  rintro ⟨cd,k,l⟩ ⟨ha,hb,hc⟩
  exact Prod.ext ha.symm (Prod.ext (iu k hb) (ju l hc))

theorem tiled_valid [DecidableEq K] {W : K → ℝ}
    (hw : ∀ k, 0 < W k) (hc : ∀ k, (tiled A B address).corners.capAt k ≤ W k) :
    (tiled A B address).Valid W :=
  ⟨tiled_partition A B address,hw,hc⟩

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
