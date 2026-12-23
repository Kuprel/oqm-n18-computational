import N18.Radial.ChartTinyArchPartner

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def piece (T : Tilt) (B : Panel) (l u : ℚ) :=
  B.sector.area T l u \ B.sector.area T l l

def regular (A : Set Table) := {x ∈ A | Interior x.1.1}

variable {T : Tilt} {B : Panel} {l u : ℚ} {x : Table}

theorem piece_meas (T : Tilt) (B : Panel) (l u : ℚ) :
    MeasurableSet (piece T B l u) := (B.sector.area_meas ..).diff (B.sector.area_meas ..)

theorem piece_lt (hx : x ∈ piece T B l u) : (l:ℝ) < (B.strip T).y x.1.1 := by
  by_contra! h
  exact hx.2 ⟨hx.1.1,⟨hx.1.2.1.1,h⟩,hx.1.2.2⟩

theorem piece_mem (hx : x ∈ B.sector.area T l u)
    (hy : (l:ℝ) < (B.strip T).y x.1.1) : x ∈ piece T B l u :=
  ⟨hx,fun e => hy.not_ge e.2.1.2⟩

theorem piece_mono (hf : u ≤ l) : regular (piece T B l u) ⊆ ∅ := by
  intro x hx
  exact ((piece_lt hx.1).not_ge (hx.1.1.2.1.2.trans (Rat.cast_le.mpr hf))).elim

theorem piece_sub (hl : l < u) : regular (piece T B l u) ⊆ (panel T B l u).cut 1 := by
  intro x hx
  exact panel_mem hl hx.1.1 hx.2 (piece_lt hx.1)

theorem piece_split {f : ℚ} (hx : x ∈ piece T B l u) :
    x ∈ piece T B l f ∨ x ∈ piece T B f u := by
  rcases le_or_gt ((B.strip T).y x.1.1) (f:ℝ) with h|h
  · exact Or.inl (piece_mem ⟨hx.1.1,⟨hx.1.2.1.1,h⟩,hx.1.2.2⟩ (piece_lt hx))
  exact Or.inr (piece_mem ⟨hx.1.1,⟨h.le,hx.1.2.1.2⟩,hx.1.2.2⟩ h)


end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
