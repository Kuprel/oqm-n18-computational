import N18.Radial.ChartMidTone

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chart.Lattice

def height (j : Fin 22) (x : ℝ) :=
  let k := catalogue j
  Hats.hat k.l k.m k.r x

theorem height_cont (j : Fin 22) : Continuous (height j) := Hats.hat_cont _ _ _

theorem height_abs (j : Fin 22) (x : ℝ) : |height j x| ≤ 1 := by
  have h := Hats.hat_range (hats j) x
  exact (abs_of_nonneg h.1).trans_le h.2

def inclineQ (a b x : ℚ) : ℚ :=
  if a = b then 1-a else (max (x-a) 0 - max (x-b) 0)/(b-a)

def heightQ (j : Fin 22) (x : ℚ) :=
  let k := catalogue j
  inclineQ k.l k.m x - inclineQ k.m k.r x

theorem heightQ_spec (j : Fin 22) (x : ℚ) :
    (heightQ j x:ℝ) = height j x := by
  simp [heightQ,inclineQ,height,Hats.hat,Hats.rise,Hats.ramp]
  split_ifs <;> push_cast <;> rfl

theorem affine (j : Fin 22) (i : Fin 13) {x y : ℝ}
    (hx : x ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ))
    (hy : y ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    height j (blend t x y) = blend t (height j x) (height j y) := by
  let s := (catalogue j).straight
  let b := (catalogue j).positive
  let f (k : Fin 22) : ℝ := if k = j then 1 else 0
  have e {r : ℝ} (hr : r ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ)) :
      height j r = blend (frac s b i r) (f (startId s b i)) (f (nextId s b i)) := by
    rw [← hat_sum s b i hr]
    rw [sum_eq_single_of_mem j (mem_univ j) (fun k _ hk => by simp [f,hk])]
    simp [f,Bank.hat,s,b,height]
  have hm : blend t x y ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ) := by
    unfold blend
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hy.1 ht.1]
    · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hy.2 ht.1]
  rw [e hm,e hx,e hy]
  unfold blend frac
  ring

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
