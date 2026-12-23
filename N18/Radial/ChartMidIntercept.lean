import N18.Radial.ChartMidCorners
import N18.Radial.ChartMidBill

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh Real Moment.Envelope

namespace Pane
variable (P : Pane) (L : Strip)

def start := L.z (sin P.a)
def stop := L.z (sin P.b)
def within := (Lattice.z L.band.val:ℝ) ≤ sin P.a ∧ sin P.b ≤ (Lattice.z (L.band.val+1):ℝ)

def AtCorners (s : ℝ) (p : V 8) (C : ℝ) :=
  interp s p (P.start L) P.c ≤ C ∧ interp s p (P.start L) P.d ≤ C ∧
  interp s p (P.stop L) P.c ≤ C ∧ interp s p (P.stop L) P.d ≤ C

variable {P L}

theorem within.support (h : P.within L) (R : Frame) (hr : R ∈ P.region) : L.supports R :=
  ⟨h.1.trans hr.1.1.le,hr.1.2.trans h.2⟩

theorem fraction (L : Strip) {R : Frame} (hr : R ∈ P.region) :
    L.z (Hats.height R) ∈ Icc (P.start L) (P.stop L) := by
  have hm : Monotone L.z := fun _ _ e =>
    div_le_div_of_nonneg_right (sub_le_sub e le_rfl)
      (sub_nonneg.mpr (Lattice.room _ _ _).le)
  exact ⟨hm hr.1.1.le,hm hr.1.2⟩

def top (P : Pane) (C M lo hi : ℝ) (flip : Bool) :=
  C + M*(P.d-P.c)^2/8 + if flip then hi else -lo

theorem intercept {p : V 9} {C M lo hi : ℝ} {flip : Bool}
    (h : P.within L) (hp : p 0 = -1)
    (hm : ∀ i, bend (tail p) i ≤ M) (hc : P.AtCorners L (dir flip) (tail p) C)
    (R : Frame) (hr : R ∈ P.region) (v : ℝ) (hv : v ∈ Icc lo hi) :
    dir flip * Shells.inner (head v (L.waves (latitude R) (longitude R))) p ≤
      P.top C M lo hi flip := by
  have h₀ : |dir flip| = 1 := by cases flip <;> norm_num [dir]
  have hz : L.z (Hats.height R) ∈ Icc (0:ℝ) 1 :=
    Lattice.frac_range _ _ _ (h.support R hr)
  have hy : longitude R ∈ Icc P.c P.d := ⟨hr.2.1.le,hr.2.2⟩
  have ⟨a,b,c,d⟩ := hc
  rw [L.waves_head _ _ _ _ _ hp,latitude_eq,sub_eq_add_neg,top]
  refine add_le_add (corner_bound h₀ hm hz (fraction L hr) hy a b c d) ?_
  cases flip
  · simpa [dir] using hv.1
  · simpa [dir] using hv.2

end Pane

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
