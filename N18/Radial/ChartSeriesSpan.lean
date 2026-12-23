import N18.Radial.ChartSeriesRange

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


def steps : List ℕ := [80,80,72,56,40,30,24,17,13,11,9]

def fromPower (p : Power.P) := Table.build steps p

theorem fromPower_ok (p : Power.P) : (fromPower p).Correct p := Table.build_ok _ _

structure Duo where
  base : Table
  dest : Table

def pair (p q : Power.P) : Duo := ⟨fromPower p,fromPower q⟩

def affine (d c w p q : ℝ) := (1-c/d)*p + (c/d+c*w)*q

def corner (D : Interval) (k : ℤ) (W P Q : Interval) : Interval :=
  let C : Interval := ⟨k,k⟩
  let a := C.mul D
  ((one.sub a).mul P).add ((a.add (C.mul W)).mul Q)

def span (D C W P Q : Interval) :=
  (corner D C.a W P Q).hull (corner D C.b W P Q)

variable {D C W P Q : Interval} {d c w p q : ℝ}

theorem corner_ok (k : ℤ) (hd : D.Holds d⁻¹) (hw : W.Holds w)
    (hp : P.Holds p) (hq : Q.Holds q) :
    (corner D k W P Q).Holds (affine d (real k) w p q) := by
  have h : (⟨k,k⟩ : Interval).Holds (real k) := ⟨le_rfl,le_rfl⟩
  have a := h.mul hd
  simp only [affine,div_eq_mul_inv]
  exact ((one_ok.sub a).mul hp).add ((a.add (h.mul hw)).mul hq)

theorem span_ok (hd : D.Holds d⁻¹) (hc : C.Holds c) (hw : W.Holds w)
    (hp : P.Holds p) (hq : Q.Holds q) :
    (span D C W P Q).Holds (affine d c w p q) := by
  have a := (corner_ok C.a hd hw hp hq).hull_left (corner D C.b W P Q)
  have b := (corner_ok C.b hd hw hp hq).hull_right (corner D C.a W P Q)
  have e (s : ℝ) : affine d s w p q = p + ((q-p)/d + w*q)*s := by
    unfold affine; ring
  change (span D C W P Q).Holds _ at a b
  rw [e] at a b ⊢
  have g : ∀ x, (span D C W P Q).Holds (p+x) ↔
      x ∈ Icc (real (span D C W P Q).a-p) (real (span D C W P Q).b-p) := by
    intro x
    simp only [Holds,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  rw [g] at a b ⊢
  rcases le_total 0 ((q-p)/d + w*q) with h|h
  · exact ⟨a.1.trans (mul_le_mul_of_nonneg_left hc.1 h),
      (mul_le_mul_of_nonneg_left hc.2 h).trans b.2⟩
  · exact ⟨b.1.trans (mul_le_mul_of_nonpos_left hc.2 h),
      (mul_le_mul_of_nonpos_left hc.1 h).trans a.2⟩

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
