import N18.Radial.ChartMidRadiusCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Whole

structure Reference where
  base : ℚ
  drift : Fast.Cache 88 ℚ

variable {k m : ℕ}

def start (g : Geometry) (F : Factor k m) (dual : Bool) (t : ℚ) : Reference :=
  let H := Fast.cache fun i => sumI fun j => Mat.read g.K i j * F.b.get j
  let c := t - (sumI fun i => F.b.get i*g.q.get i:ℤ) / ((priceUnit:ℚ)*qden)
  let p := (F.p:ℚ)/priceUnit
  let C := (sumI fun i => F.b.get i*H.get i:ℤ)/(2*(unit:ℚ)*priceUnit^2) +
    p*t + (sumI fun i => F.b.get i*F.l.get i:ℤ)/(priceUnit:ℚ)^2*c
  let d := Fast.cache fun i =>
    let correction := if dual then
      (sumI fun j => Mat.read g.K i j*g.z.get j:ℤ)/((unit:ℚ)*zden)
      else 0
    (H.get i:ℚ)/((unit:ℚ)*priceUnit) + p*((g.q.get i:ℚ)/qden) +
      c*((F.l.get i:ℚ)/priceUnit) - correction
  ⟨C,d⟩

def driftQ (B : Reference) (i : Fin 88) (j : Fin (k+1)) : ℚ :=
  firstRow (B.drift.get i) (fun _ => 0) j

def priceI (B : Reference) (X : Block 88 (k+1)) : Mat 88 (k+1) :=
  Mat.save fun i j => ⌊((X i j:ℚ)/priceUnit^2 + driftQ B i j)*priceUnit⌋

def marginQ (η : ℚ) := η + 1/100000000

def threshold (B : Reference) (η : ℚ) (k : ℕ) (a d : ℤ) : ℤ :=
  ⌊(B.base + (((a:ℚ)/priceUnit)^2-((d:ℚ)/priceUnit)^2)/2 - marginQ η -
    16*((k+1:ℚ)*(1/priceUnit)))*normDen⌋

def multiplier (t : ℤ) := t * (normDen/priceDen)

theorem floor_close (x : ℚ) : |(x:ℝ)-price ⌊x*priceUnit⌋| ≤ price 1 := by
  have h : ((⌊x*priceUnit⌋:ℤ):ℝ) ≤ (x:ℝ)*priceUnit := by
    exact_mod_cast Int.floor_le (x*(priceUnit:ℚ))
  have e : (x:ℝ)*priceUnit ≤ ((⌊x*priceUnit⌋:ℤ):ℝ)+1 := by
    exact_mod_cast (Int.lt_floor_add_one (x*(priceUnit:ℚ))).le
  unfold price
  rw [Int.cast_one,abs_le]
  constructor
  · rw [← neg_div,div_le_iff₀ price_pos,sub_mul,div_mul_cancel₀ _ price_pos.ne']
    linarith
  · rw [le_div_iff₀ price_pos,sub_mul,div_mul_cancel₀ _ price_pos.ne']
    linarith

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
