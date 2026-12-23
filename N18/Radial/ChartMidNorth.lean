import N18.Radial.ChartMidMass

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chart.Lattice

def north (j : Fin 22) : ℚ :=
  let a := catalogue j
  if (a.straight,a.positive) = (true,true) then min a.m (19/200) / ((19/200)*(381/400))
  else 0

def qVec : V 88 := fun i =>
  if (index88.symm i).2 = 0 then (north (index88.symm i).1:ℝ) else 0

theorem spans {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ∃ i : Fin 13, x ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ) := by
  have h : x ∈ Ioc (z 0:ℝ) (z 13:ℝ) := by
    rwa [ends.1,ends.2,Rat.cast_zero,Rat.cast_one]
  obtain ⟨i,h⟩ := Mesh.cover_chain (f:=fun j => (z j:ℝ)) h
  exact ⟨i,h.1.le,h.2⟩

set_option maxRecDepth 8192 in
theorem knot_side : ∀ i : Fin 13, (catalogue (nextId true true i)).m ≤ 19/200 ∨
    19/200 ≤ (catalogue (startId true true i)).m := by decide +kernel

theorem min_blend {l r x : ℝ} (hr : l < r) (hx : x ∈ Icc l r)
    (h : r ≤ 19/200 ∨ 19/200 ≤ l) :
    blend ((x-l)/(r-l)) (min l (19/200) / ((19/200)*(381/400)))
      (min r (19/200) / ((19/200)*(381/400))) =
      min x (19/200) / ((19/200)*(381/400)) := by
  have h0 := (sub_pos.mpr hr).ne'
  rcases h with h|h
  · rw [min_eq_left (hr.le.trans h),min_eq_left h,min_eq_left (hx.2.trans h),blend]
    field_simp
    ring
  · rw [min_eq_right h,min_eq_right (h.trans hr.le),min_eq_right (h.trans hx.1),blend]
    ring

theorem north_sum (s b : Bool) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    (∑ j, (north j:ℝ)*Bank.hat j s b x) =
      if (s,b) = (true,true) then min x (19/200) / ((19/200)*(381/400)) else 0 := by
  obtain ⟨i,hi⟩ := spans hx
  rw [hat_sum s b i hi]
  have l := (lower_key s b i).1.symm
  have r := (upper_key s b i).1.symm
  by_cases h : (s,b) = (true,true)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have h₁ : Lattice.high true true i ≤ 19/200 ∨ 19/200 ≤ Lattice.low true true i := by
      unfold Lattice.high Lattice.low
      rcases knot_side i with e|e
      · left
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr e
      · right
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr e
    simp only [north,l,r,if_true,Rat.cast_div,Rat.cast_mul,Rat.cast_min,Rat.cast_ofNat]
    exact min_blend (room _ _ _) (inside _ _ _ hi) h₁
  · simp [north,l,r,h,blend]

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
