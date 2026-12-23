import N18.Radial.ChartLatitudeBand
import N18.Radial.ChartLatitudeSite
import N18.Radial.ChartLatitudeSolveProof
import N18.Radial.ChartFirstPanelBatch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover
open Mesh Tiny North Fixed Fixed.Interval Fixed.Series


abbrev Pair := ℕ × ℕ

def width (s : Pair) : Interval := ⟨(Pay.ratio s.1).a,(Pay.ratio s.2).b⟩

theorem width_ok {s : Pair} {x : ℝ} (h : x ∈ Icc (rad s.1) (rad s.2)) :
    (width s).Holds x :=
  ⟨(Pay.ratio_ok s.1).1.trans h.1,h.2.trans (Pay.ratio_ok s.2).2⟩

def heights (i : Fin 13) : Interval :=
  ⟨(coefficient (Lattice.z i.val)).a,(coefficient (Lattice.z (i.val+1))).b⟩

theorem heights_ok {L : Lattice.Layout} {v : L.Cells} {R : Frame}
    (h : (L.grid.tile v).owns R) : (heights v.2.1.1).Holds (Hats.height R) := by
  let i := v.2.1.1
  have b := L.larger i v.2.1.2 h.1
  obtain ⟨p,q,r⟩ := Lattice.breaks i
  have h₁ : (0:ℝ) ≤ Lattice.z i.val := by exact_mod_cast p
  have h₂ : (Lattice.z i.val:ℝ) < Lattice.z (i.val+1) := by exact_mod_cast q
  have h₃ : (Lattice.z (i.val+1):ℝ) ≤ 1 := by exact_mod_cast r
  rw [Lattice.angle,Lattice.angle,Real.sin_arcsin (by linarith only [h₁]) (h₂.le.trans h₃),
      Real.sin_arcsin (by linarith only [h₁,h₂]) h₃] at b
  exact ⟨(coefficient_ok _).1.trans b.1.le,b.2.trans (coefficient_ok _).2⟩

def strip (C T : Pair) (i : Fin 13) : Band := ⟨width C,width T,heights i⟩

def base (polar : Bool) := if polar then Records.polar else Records.low

theorem base_eq {polar : Bool} {t : ℝ} (phase : polar = true ↔ 99/100 ≤ t) :
    base polar = (Source.first t).data := by
  unfold base Source.first
  by_cases h : polar = true
  · rw [if_pos h,if_pos (phase.mp h)]; rfl
  · rw [if_neg h,if_neg (mt phase.mpr h)]; rfl

def floorRate (B : Band) (P Q : Slopes) :=
  min (B.eval false P Q).a (B.eval true P Q).a

def rates (C T : Pair) (polar : Bool) : Fast.Cache 13 ℤ :=
  let P := Slopes.pack .axis (base polar)
  let Q := Slopes.pack .axis Records.outer
  Fast.cache fun i => floorRate (strip C T i) P Q

def clip (n : ℤ) := min (Fixed.unit*471/500) (max 0 n)

theorem clip_range (n : ℤ) : real (clip n) ∈ Icc (0:ℝ) (471/500) := by
  have lo : 0 ≤ clip n :=
    le_min (by decide) (le_max_left _ _)
  have hi : clip n ≤ Fixed.unit*471/500 := min_le_left _ _
  exact ⟨real_zero.ge.trans (real_le lo),
    (real_le hi).trans (by norm_num [real,Fixed.unit])⟩

def coefficientAt (n : ℤ) (l : ℕ) :=
  let q := clip n + clip n
  (⟨q,q⟩ : Interval).mul (Pay.ratio l)

def table (r : Fast.Cache 13 ℤ) (l : ℕ) :=
  Fast.cache fun i => Fast.Word.encode (coefficientAt (r.get i) l)

def weight (r : Fast.Cache 13 ℤ) (l : ℕ) (i : Fin 13) :=
  (2*real (clip (r.get i)))*rad l

theorem weight_ok (r : Fast.Cache 13 ℤ) (l : ℕ) (i : Fin 13) :
    ((table r l).get i).interval.Holds (weight r l i) := by
  simp only [table,Fast.cache_ok,Fast.Word.encode_ok,coefficientAt,weight]
  apply Interval.Holds.mul _ (Pay.ratio_ok _)
  simp [Holds,real_add,two_mul]

theorem weight_nn (r : Fast.Cache 13 ℤ) (l : ℕ) (i : Fin 13) :
    0 ≤ weight r l i :=
  mul_nonneg (mul_nonneg (by norm_num) (clip_range _).1) (by unfold rad; positivity)

end Chart.Latitude.Cover
end
end N18.Interpolation.LabelLaw.Ball
