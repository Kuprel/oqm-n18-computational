import N18.Radial.ChartMidPlank
import N18.Radial.ChartMidClearingProof

namespace N18.Radial.Fast.Refine.Latitude.Timber

open Porch (Saved Panel save)

theorem unpack_row {f : Slot → ℤ} {v : PriceRows.Block} (e : v = PriceRows.row f)
    (h : v.valid = true) : unpack v = f := by
  subst v
  simp only [PriceRows.row,PriceRows.pack,PriceRows.allowed,Bool.and_eq_true] at h
  obtain ⟨⟨ha,hb,hc⟩,hd,he,hf⟩ := h
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> fin_cases b
  · exact (PackedCost.bounded hd).1
  · exact (PackedCost.bounded he).1
  · exact (PackedCost.bounded hf).1
  · exact (PackedCost.bounded ha).1
  · exact (PackedCost.bounded hb).1
  · exact (PackedCost.bounded hc).1

theorem avg_eq {x y : UInt64} (a : Low x) (b : Low y) :
    ((avg x y).toNat : ℤ) = Spot.mean x.toNat y.toNat := by
  rw [avg_nat a b]
  unfold Spot.mean up
  omega

theorem unpack_avg {x y : PriceRows.Block} (hx : Bounded x) (hy : Bounded y) :
    unpack (average x y) = fun i => Spot.mean (unpack x i) (unpack y i) := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨u,v,w,q,r,s⟩ := hy
  funext i
  rcases i with ⟨i,j⟩
  cases i <;> fin_cases j
  · exact avg_eq d q
  · exact avg_eq e r
  · exact avg_eq f s
  · exact avg_eq a u
  · exact avg_eq b v
  · exact avg_eq c w

theorem saved_eq {x y : Saved} (h : x.point = y.point) : x = y := by
  rcases x with ⟨p,a,b,rfl,rfl⟩
  rcases y with ⟨q,c,d,rfl,rfl⟩
  cases h
  rfl

theorem middle_eq (x y : Saved) : middle x y = save (Porch.midpoint x.point y.point) := by
  rw [middle]
  split
  · rename_i h
    apply saved_eq
    simp only [save,Porch.midpoint,Porch.blend_eq,
      unpack_avg (bounded_row x.ha h.1) (bounded_row y.ha h.2.1),
      unpack_avg (bounded_row x.hb h.2.2.1) (bounded_row y.hb h.2.2.2),
      unpack_row x.ha h.1,unpack_row y.ha h.2.1,
      unpack_row x.hb h.2.2.1,unpack_row y.hb h.2.2.2]
  · rfl

theorem line_eq : line = Porch.line := by
  funext q a
  simp only [line,Porch.line,middle_eq]

theorem cover_eq : cover = Porch.cover := by
  funext n T use q xs
  induction n generalizing T q xs with
  | zero => cases T <;> rfl
  | succ n ih =>
    cases T with
    | leaf => rfl
    | fork =>
      rw [cover,Porch.cover]
      cases (Porch.view q).cut false with
      | none => rfl
      | some a => simp only [line_eq,ih]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem collect_eq : collect (r:=r) (c:=c) = Porch.collect := by
  funext Z H
  simp only [collect,Porch.collect,cover_eq]

theorem run_eq : run (r:=r) (c:=c) = Joint.run := by
  rw [← Tender.run_eq]
  funext D dy X H depth fuel R M
  unfold run Tender.run
  rw [collect_eq]

end N18.Radial.Fast.Refine.Latitude.Timber
