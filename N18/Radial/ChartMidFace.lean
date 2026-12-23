import N18.Radial.ChartMidProjectLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Strip

variable {k : ℕ} (L : Strip) (dual : Bool) (B : Block 88 (k+1))

def face : Block 9 (k+1) :=
  Fin.cons (fun j => if j=0 then -priceUnit else 0) (L.signed dual B)

theorem face_act (u : V k) :
    L.restrictVec (signedPoint dual (act (augment dual (shellReal B)) (head 1 u))) =
      act (shellReal (L.face dual B)) (head 1 u) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [restrictVec,embed,Fin.cons_zero,signed_zero]
    simp [act,Shells.inner,shellReal,face,head,Fin.sum_univ_succ]
  | succ i =>
    have v := congrFun (L.affine_act dual (shellReal B) u) i
    rw [L.signed_eq] at v
    simpa only [tail,act,Shells.inner,shellReal,face,Fin.cons_succ] using v

theorem price_bound {w : Site} {E : Set Frame} {G : Matrix9} {r : Ticket} {q : ℝ}
    (h : Prices w (points dual (shellReal B)) L.straight L.positive E (r.quad L G))
    (e : ((Book.decode (r.compute G)).compose (shellReal (L.face dual B))).Ceiling q)
    (p : V 89) (hp : p ∈ points dual (shellReal B)) :
    (∫ R in E, w.pay p (tag L.straight L.positive R) ∂uniform) ≤ q := by
  obtain ⟨u,hu,rfl⟩ := hp
  have v := h _ ⟨u,hu,rfl⟩ (signed_zero dual _ u)
  rw [Ticket.correct,Quad.compose_value,select_act,face_act,← Quad.compose_value] at v
  exact v.trans (e.valid u hu)

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
