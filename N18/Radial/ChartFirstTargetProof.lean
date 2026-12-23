import N18.Radial.ChartFirstTarget
import N18.Radial.ChartFirstChargesProof

namespace N18.Radial.Fast.ShortProduct.Target

theorem product_eq (x y : Word) : product x y = mul x y := by
  simp only [product,mul_eq,Word.prod]
  cases h : y.isZero <;> simp

theorem speed_eq (G : Geometry) (P : Partials) (i : Pair) :
    speed G P i = rate G P i := by
  simp only [speed,rate,product_eq]

theorem tilt_eq (G : Geometry) (B : Triple Partials) (P : Partials) (i : Pair) :
    tilt G B P i = slope G B P i := by
  simp only [tilt,slope,product_eq]

theorem arc_eq (G : Geometry) (P : Partials) (v : Vector) (m : Matrix) (i : Pair) :
    arc G P v m i = swing G P v m i := by
  simp only [arc,swing,product_eq,speed_eq]
  split
  · rename_i h
    have z : ∀ x, mul x (v i) = Word.zero := by simp [mul_eq,Word.prod,h]
    rw [z,mul_eq,Static.prod_zero,Static.prod_zero]
  · rfl

theorem coeff_eq (G : Geometry) (B : Triple Partials) (P : Partials) :
    coeff G B P = diagonal G B P := by
  funext i
  simp only [coeff,diagonal,arc_eq,product_eq,tilt_eq]

theorem envelope_eq (G : Geometry) (A : Triple Library) (P : Triple Edges.Shelf)
    (l : Lookup) (p : Edges.Request) :
    envelope G A P l p = bound G A P l p := by
  simp only [envelope,bound,coeff_eq]

theorem totals_eq (U : RowFrame) (J : Edges.Store) (y ny : Word) :
    totals U J y ny = Charges.totals U J y ny := by
  simp only [totals,Charges.totals,envelope_eq]

theorem fields_eq {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input)
    (b t : Word) (top : Bool) (J : Edges.Store) :
    fields D I b t top J = ShortProduct.fields D I b t top J := by
  rw [← Charges.fields_eq]
  simp only [fields,Charges.fields,totals_eq]

end N18.Radial.Fast.ShortProduct.Target

namespace N18.Radial.Fast.PriceRows.Prepared

open Refine

variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem atPoint_eq (dual : Bool) (D : Board (fun i => r i+1) (k+1))
    (U : Reserve) (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ)
    (gamma : Word) (f : ℤ → Bool) :
    atPoint dual D U dy I J M W c t P extra depth q gamma f =
      Direct.atPoint dual D U dy I J M W c t P extra depth q gamma f := by
  simp only [atPoint,Direct.atPoint,ShortProduct.Charges.field_eq]

end N18.Radial.Fast.PriceRows.Prepared
