import N18.Radial.ChartFastCost
import N18.Radial.ChartFastGeometryProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


theorem sum4_eq (f : Pair → ℤ) : sum4 f = ∑ i, f i := by
  simp only [sum4,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

namespace Enclosure

variable (E T : Enclosure)

@[simp] theorem zero_ok : zero.see = Series.Enclosure.zero := by
  simp [zero,see,Series.Enclosure.zero]

@[simp] theorem add_ok : (E.add T).see = E.see.add T.see := by
  simp [add,see,Series.Enclosure.add]

@[simp] theorem signed_ok (b : Bool) : (E.signed b).see = E.see.signed b := by
  cases b <;> simp [signed,see,Series.Enclosure.signed]

@[simp] theorem sub_ok : (E.sub T).see = E.see.sub T.see := by
  rw [sub,add_ok,signed_ok,Series.Enclosure.sub]

@[simp] theorem hull_ok : (E.hull T).see = E.see.hull T.see := by
  simp [hull,see,Series.Enclosure.hull]

@[simp] theorem positive_ok : E.positive.see = E.see.positive := by
  by_cases h : E.v.b < 0
  · have h' : E.see.v.b < 0 := h
    rw [positive, if_pos h,Series.Enclosure.positive, if_pos h', zero_ok]
  have h' : ¬ E.see.v.b < 0 := h
  rw [positive,if_neg h,Series.Enclosure.positive,if_neg h']
  by_cases w : E.v.a < 0
  · have w' : E.see.v.a < 0 := w
    rw [if_pos w,if_pos w',hull_ok,zero_ok]
  have w' : ¬ E.see.v.a < 0 := w
  rw [if_neg w,if_neg w']

theorem demand_ok (f : Bool → Enclosure) :
    (demand f).see = Series.Enclosure.demand (fun i => (f i).see) := by
  rw [demand,add_ok,positive_ok,positive_ok]
  rfl

theorem upper_ok (i j : Pair) : E.upper i j = E.see.upper i j := rfl

theorem limit_ok : E.limit = E.see.limit := by
  rw [limit,sum4_eq]
  rfl

theorem fine_ok : E.fine = E.see.fine := by
  rw [fine,sum4_eq]
  rfl

theorem coarse_ok : E.coarse = E.see.coarse := by
  simp only [coarse,sum4_eq]
  rfl

theorem bottom_ok (d δ : ℤ) : E.bottom d δ = E.see.bottom d δ := by
  rw [bottom,fine_ok,limit_ok,coarse_ok]
  rfl

theorem bill_ok (f : Bool → Word) :
    bill f = Series.Enclosure.bill (fun i => (f i).interval) := rfl

end Enclosure
end N18.Radial.Fast
