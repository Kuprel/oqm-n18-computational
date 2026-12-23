import N18.Radial.ChartFormula

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh Real Threshold N18.Interpolation.LabelLaw.Ball.Offers

abbrev Field := Bool → Bool → ℝ → ℝ → ℝ

def Represents (d : Table → ℝ) (F : Field) :=
  ∀ R, Interior R → ∀ s b, d ((R,s),b) = F s b (latitude R) (longitude R)

theorem inner_rep {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1) :
    Represents (required hp hq (tilt t ht)) (Chart.inner (bias p) t) :=
  fun _ hR => required_eq hp ht hR hq

theorem outer_rep {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1) :
    Represents (Bridge.needed hp hq (tilt t ht)) (Chart.outer (bias p) t) :=
  fun _ hR => needed_eq hp ht hR hq

def approx (_P : Tile) (V : Bool → Bool → ℝ) (x y : ℝ) :=
  bilinear x y (V false false) (V false true) (V true false) (V true true)

def atTile (P : Tile) (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  f (blend x P.a P.b) (blend y P.d P.e)

variable {I K : Type} {G : Grid I K} {W m : K → ℝ} {d : Table → ℝ} {F : Field}

def Compare (G : Grid I K) (W m : K → ℝ) (F : Field) (L : ℝ → ℝ → Prop) :=
  ∀ i, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    L (approx (G.tile i) (G.sample m W i) x y)
      (atTile (G.tile i) (F (G.kind i).1 (G.kind i).2) x y)

theorem transfer (hf : Represents d F) {L : ℝ → ℝ → Prop} (h : Compare G W m F L) :
    G.controls W m (fun z v => L v (d z)) := by
  intro i R hR hT
  obtain ⟨hx,hy⟩ := (G.tile i).inside hT
  have hv := h i _ hx _ hy
  rw [atTile,Tile.lat_blend,Tile.lon_blend] at hv
  rw [Grid.atNode,hf _ hR]
  exact hv

end Chart
end
end N18.Interpolation.LabelLaw.Ball
