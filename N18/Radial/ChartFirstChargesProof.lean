import N18.Radial.ChartFirstCharges
import N18.Radial.ChartFirstSetupProof

namespace N18.Radial.Fast.ShortProduct.Charges

open Refine N18.Interpolation.LabelLaw.Ball.Chart.Fixed

theorem lower_eq (s : Bool) (v : Word) : lower s v = (v.flip s).a := by
  cases s <;> simp [lower,Word.flip,Interval.opp]

theorem upper_eq (s : Bool) (v : Word) : upper s v = (v.flip s).b := by
  cases s <;> simp [upper,Word.flip,Interval.opp]

theorem net_eq (A : Anchor) (W : Sizes) (g : Pair) (a : Bool) (x : Corners) :
    net g.2 x = noLoss A W g a x := by
  rcases g with ⟨u,_|_⟩ <;>
    simp [net,noLoss,Enclosure.fine,Enclosure.upper,Enclosure.signed,lower,upper,
      Word.flip,Interval.opp,sum4]

theorem active_part (E : Enclosure) (i : Pair) :
    (if E.v.b < 0 then 0 else if E.v.a < 0 then min (E.h i i).a 0 else (E.h i i).a) =
      (E.positive.h i i).a := by
  rw [Enclosure.positive]
  split
  · rfl
  · split
    · simp [Enclosure.hull,Enclosure.zero,Interval.hull,Interval.block]
    · rfl

theorem active_eq (s : Bool) (E : Enclosure) (i : Pair) :
    active s E i = ((E.signed s).positive.h i i).a := by
  rw [← active_part, active]
  simp only [ite_apply,lower_eq,upper_eq]
  cases s <;> rfl

theorem price_eq (A : Anchor) (W : Sizes) (R : Rates) (δ : ℤ) (s : Bool) (x : Two Corners) :
    price s x.t x.f = Corners.charge x.get s true R A W δ := by
  simp only [price,Corners.charge,if_true,upper_eq,Enclosure.bill,Enclosure.demand,
    Enclosure.fine,Enclosure.upper,Enclosure.add,active_eq,sum4,Word.a_ok,Word.add_ok,Interval.add]
  rfl

theorem totals_eq (U : RowFrame) (J : Edges.Store) (y ny : Word) :
    totals U J y ny = ShortProduct.totals U J y ny := by
  cases h : U.R.top
  · simp only [totals,ShortProduct.totals,h,Bool.false_eq_true,if_false]
  · simp only [totals,ShortProduct.totals,h,if_true]
    apply congrArg save4
    funext g
    exact price_eq _ _ _ _ _ _

theorem vertex_eq (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :
    vertex U J K y ny = Static.vertex U J K y ny := by
  simp only [vertex,Static.vertex,← net_eq]

variable {k : ℕ} {r : Fin 13 → ℕ}

theorem field_eq (D : Board r k) (I : Input) (b t : Word) (J : Edges.Store) :
    field D I b t J = Static.field D I b t J := by
  simp only [field,Static.field,vertex_eq]

theorem fields_eq (D : Board r k) (I : Input) (b t : Word) (top : Bool) (J : Edges.Store) :
    fields D I b t top J = ShortProduct.fields D I b t top J := by
  simp only [fields,ShortProduct.fields,totals_eq]

end N18.Radial.Fast.ShortProduct.Charges
