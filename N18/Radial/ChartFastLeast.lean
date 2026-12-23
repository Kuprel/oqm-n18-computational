import N18.Radial.ChartFastLower

namespace N18.Radial.Fast


namespace Word

theorem i64_min (x y : Int64) : (min x y).toInt = min x.toInt y.toInt := by
  change (if x ≤ y then x else y).toInt = _
  simp only [Int64.le_iff_toInt_le, min_def]
  split <;> rfl

theorem down_min (x y : ℤ) :
    min (x / 2199023255552) (y / 2199023255552) = (min x y) / 2199023255552 := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, min_eq_left (Int.ediv_le_ediv (by decide) h)]
  · rw [min_eq_right h, min_eq_right (Int.ediv_le_ediv (by decide) h)]

def FitsPair (a b c d : Int64) :=
  Short (absWord a) (absWord c) ∧ Short (absWord a) (absWord d) ∧
  Short (absWord b) (absWord c) ∧ Short (absWord b) (absWord d)

variable {a b c d : Int64} (ha : light a = true) (hb : light b = true)
    (hc : light c = true) (hd : light d = true)

theorem fitsPair (h : small a b c d = true) : FitsPair a b c d := by
  simp only [small, Bool.and_eq_true,bne_iff_ne, lower] at h
  exact ⟨short_of_rounded _ _ _ h.1.1.1,short_of_rounded _ _ _ h.1.1.2,
    short_of_rounded _ _ _ h.1.2, short_of_rounded _ _ _ h.2⟩

include ha hb hc hd in
theorem least_eq (h : FitsPair a b c d) :
    (least a b c d).toInt = min (min (a.toInt*c.toInt) (a.toInt*d.toInt))
      (min (b.toInt*c.toInt) (b.toInt*d.toInt)) / 2199023255552 ∧
      -9223372036854775808 < (least a b c d).toInt := by
  obtain ⟨u,v,w,x⟩ := h
  have p := lower_eq ha hc u
  have q := lower_eq ha hd v
  have r := lower_eq hb hc w
  have s := lower_eq hb hd x
  simp only [least, i64_min]
  constructor
  · simp only [p.1,q.1,r.1,s.1,down_min]
  · exact lt_min (lt_min p.2 q.2) (lt_min r.2 s.2)

include ha hb hc hd in
theorem top_eq (h : FitsPair a b c d) :
    (-least (-a) (-b) c d).toInt = -((-max (max (a.toInt*c.toInt) (a.toInt*d.toInt))
      (max (b.toInt*c.toInt) (b.toInt*d.toInt))) / 2199023255552) := by
  have v : FitsPair (-a) (-b) c d := by
    simpa only [FitsPair, abs_neg_same ha, abs_neg_same hb] using h
  have w := least_eq (light_neg ha).2 (light_neg hb).2 hc hd v
  rw [neg_eq _ w.2,w.1,(light_neg ha).1,(light_neg hb).1]
  have t (x y : ℤ) : -max x y = min (-x) (-y) := by omega
  simp only [neg_mul,t]

end Word
end N18.Radial.Fast
