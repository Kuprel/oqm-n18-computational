import N18.Radial.MeshEstimate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase N18.Interpolation.LabelLaw.Ball.Offers

structure Interior (R : Frame) : Prop where
  height : Hats.height R ∈ Ioo (0:ℝ) 1
  longitude : Mesh.longitude R ∈ Ioc (0:ℝ) π
  regular : ∀ i, slot R i = factor i (Mesh.longitude R)

theorem almost : ∀ᵐ x ∂tableLaw, Interior x.1.1 := by
  apply table_ae
  intro s b
  filter_upwards [height_pos,height_lt,longitude_pos,longitude_factor] with R h h' g e
  exact ⟨⟨h,h'⟩,⟨g,(longitude_range R).2⟩,e⟩

namespace Grid
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K] {G : Grid I K}
    {W : K → ℝ}

def partition (G : Grid I K) :=
  ∀ (z φ : ℝ), z ∈ Ioo (0:ℝ) 1 → φ ∈ Ioc (0:ℝ) π → ∀ ab, ∃! i,
    ab = G.kind i ∧ z ∈ Ioc (sin (G.tile i).a) (sin (G.tile i).b) ∧
    φ ∈ Ioc (G.tile i).d (G.tile i).e

structure Valid (G : Grid I K) (W : K → ℝ) : Prop where
  cover : G.partition
  positive : ∀ k, 0 < W k
  paid : ∀ k, G.corners.capAt k ≤ W k

variable (C : G.Valid W)

def Valid.rule (C : G.Valid W) := G.corners.combine W C.positive C.paid

def atNode (G : Grid I K) (i : I) (R : Frame) : Table := ((R,(G.kind i).1),(G.kind i).2)

def controls (G : Grid I K) (W v : K → ℝ) (P : Table → ℝ → Prop) :=
  ∀ i R, Interior R → (G.tile i).owns R → P (G.atNode i R) (G.localValue v W i R)

theorem Valid.apply {P : Table → ℝ → Prop} {v : K → ℝ} (h : G.controls W v P) :
    ∀ᵐ x ∂tableLaw, P x (C.rule.evaluate v x) := by
  filter_upwards [almost] with x hx
  obtain ⟨i,hi,hs⟩ := C.cover _ _ hx.height hx.longitude (x.1.2,x.2)
  have ho : G.owns x i := hi
  have eq : x = G.atNode i x.1.1 := by
    simp only [atNode,← hi.1]
  rw [Valid.rule,G.evaluate C.positive C.paid ho hs]
  exact (show P x _ from eq.symm ▸ (h i x.1.1 hx hi.2))

end Grid
end Mesh
end
end N18.Interpolation.LabelLaw.Ball
