import N18.Radial.ChartMidLedger
import N18.Radial.ChartMidTicket

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Envelope

namespace Book

def entry (x : ℤ) := (x:ℝ)/Ledger.den

def decode {n : ℕ} (P : Ledger n) : Quad n :=
  ⟨fun i j => entry (P.K i j),fun i => entry (P.vec.get i),entry P.base⟩

theorem decode_add {n : ℕ} (P Q : Ledger n) :
    decode (P.add Q) = (decode P).add (decode Q) := by
  simp [decode,Ledger.add,Ledger.K,entry,Quad.add,add_div]

theorem decode_empty (n : ℕ) : decode (Ledger.empty n) = Quad.zero n := by
  simp [decode,Ledger.empty,Ledger.K,entry,Quad.zero]
  exact ⟨rfl,rfl⟩

theorem one (G : Matrix9) (i : Fin 9) :
    act (matrixReal G) unity i = real (Ledger.one G i) := by
  rw [act,unity_dot]
  simp only [Ledger.one,matrixReal,real_add]

theorem two (G : Matrix9) :
    cross (matrixReal G) unity unity = real (Ledger.one G 1 + Ledger.one G 5) := by
  rw [cross,inner_comm,unity_dot,one,one,real_add]

theorem lin (area d a : ℤ) (flip : Bool) :
    slope flip (real area) (price d) (rate a) =
      (Ledger.lin area d a flip:ℝ) / ((priceDen:ℝ)*priceUnit) := by
  cases flip <;> norm_num [Envelope.slope,Envelope.prior,Envelope.dir,price,rate,real,Ledger.lin,unit,priceUnit,priceDen] <;>
    ring

theorem kernel (a x : ℤ) :
    rate a * real x = entry (a*priceUnit*priceUnit*x) := by
  norm_num [entry,real,rate,Ledger.den,unit,priceDen,priceUnit]
  ring

theorem linear (area d a x : ℤ) (flip : Bool) :
    slope flip (real area) (price d) (rate a) * real x =
      entry (Ledger.lin area d a flip*priceUnit*x) := by
  rw [lin]
  norm_num [real,entry,Ledger.den,unit,priceDen,priceUnit]
  ring

end Book

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
