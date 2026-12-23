import N18.Radial.ChartMidDecode

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Envelope

namespace Book

theorem fixed (a area norm eps x d : ℤ) (flip : Bool) :
    let L := 1+price norm
    let t := rate a*price d^2
    let b := slope flip (real area) (price d) (rate a)
    let z := norm+priceUnit
    t*real x + budget (real eps) L (rate a) b t =
      entry (a*d*d*x + eps*(a*z*z + 2*mag (Ledger.lin area d a flip)*z + 4*(a*d*d))) := by
  dsimp only
  rw [Envelope.budget,lin,abs_div,abs_of_pos (mul_pos rate_pos price_pos)]
  have h (y : ℤ) : (mag y:ℝ) = |(y:ℝ)| := by
    unfold mag
    split
    · rw [Int.cast_neg,abs_of_neg (by exact_mod_cast ‹y < 0›)]
    · rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt ‹¬y < 0›)]
  simp only [entry,Int.cast_add,Int.cast_mul,h,Int.cast_ofNat,real,rate,price,
    Ledger.den]
  have := unit_cast
  have := price_pos
  have := rate_pos
  field_simp
  ring

theorem piece (G : Matrix9) (eps norm area d a : ℤ) (flip : Bool) :
    decode (Ledger.integrate G eps norm area d a flip) =
      Quad.piece (matrixReal G) unity (real eps) (1+price norm) (rate a)
        (slope flip (real area) (price d) (rate a)) (rate a*price d^2) := by
  simp only [decode,Ledger.integrate,Ledger.K,Fast.cache_ok,Quad.piece,
    one,two,linear,fixed]
  exact congrArg (fun K : Rect 9 9 => Quad.mk K _ _)
    (funext (fun i => funext (fun j => (kernel a (get9 G i j)).symm)))

end Book

def Ticket.compute (r : Ticket) (G : Matrix9) :=
  Ledger.integrate G gap r.norm r.area r.d r.a r.flip

theorem Ticket.correct (r : Ticket) (L : Strip) (G : Matrix9) :
    r.quad L G = (Book.decode (r.compute G)).compose L.select := by
  rw [compute,Book.piece]
  rfl

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
