import N18.Radial.ChartMidJoined

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Whole

def scale (d : ℤ) (x : ℚ) := x.num*d/x.den

def z (i : Fin 88) :=
  scale zden (whole (index88.symm i).1 (index88.symm i).2)

def q (i : Fin 88) :=
  if (index88.symm i).2 = 0 then scale qden (north (index88.symm i).1) else 0

def adjacent (i j : Fin 22) : ℤ :=
  let a := catalogue i
  let b := catalogue j
  if i = j then scale 6000 (a.r-a.l) else
    if i.val+1=j.val then scale 3000 (a.r-a.m) else
      if j.val+1=i.val then scale 3000 (b.r-b.m) else 0

structure Cut where
  width : ℚ
  left : Fast.Cache 22 ℚ
  right : Fast.Cache 22 ℚ

def cuts := Fast.cache fun i : Fin 13 =>
  let u := Lattice.z i.val
  let v := Lattice.z (i.val+1)
  Cut.mk (v-u) (Fast.cache fun j => heightQ j u) (Fast.cache fun j => heightQ j v)

def pairSum (c : Fast.Cache 13 Cut) (j k : Fin 22) : ℚ :=
  ∑ i, let t := c.get i
       let x := t.left.get j
       let y := t.right.get j
       let p := t.left.get k
       let q := t.right.get k
       t.width*((2*x*p+x*q+y*p+2*y*q)/6)

theorem pairSum_eq (i j : Fin 22) : pairSum cuts i j = overlap i j := by
  simp only [pairSum,cuts,Fast.cache_ok,overlap,segment]

def agrees (c : Fast.Cache 13 Cut) :=
  decide (∀ i j, key i = key j → (adjacent i j:ℚ) = pairSum c i j*18000)

theorem adjacent_eq (i j : Fin 22) (e : key i = key j) :
    (adjacent i j:ℝ) = (overlap i j:ℝ)*18000 := by
  have h := of_decide_eq_true (show agrees cuts from by native_decide) i j e
  rw [pairSum_eq] at h
  have w := congrArg (fun x : ℚ => (x:ℝ)) h
  simpa only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_ofNat] using w

def basis (i j : Fin 22) (a b : Fin 4) : ℤ :=
  if key i = key j then
    if a = b then adjacent i j * (if a = 0 then 2 else 1) else 0
  else 0

def G (i j : Fin 88) :=
  basis (index88.symm i).1 (index88.symm j).1 (index88.symm i).2 (index88.symm j).2

theorem z_eq (i : Fin 88) : (z i:ℝ) = total i*zden := by
  have h : ∀ t : Fin 88, (z t:ℚ) =
      whole (index88.symm t).1 (index88.symm t).2*zden := by native_decide
  rw [total]
  have w := congrArg (fun x : ℚ => (x:ℝ)) (h i)
  simpa only [Rat.cast_intCast,Rat.cast_mul] using w

theorem q_eq (i : Fin 88) : (q i:ℝ) = qVec i*qden := by
  have h : ∀ t : Fin 88, (q t:ℚ) =
      (if (index88.symm t).2 = 0 then north (index88.symm t).1 else 0)*qden := by native_decide
  rw [qVec]
  have w := congrArg (fun x : ℚ => (x:ℝ)) (h i)
  simpa only [Rat.cast_intCast,Rat.cast_mul,apply_ite (fun x : ℚ => (x:ℝ)),Rat.cast_zero] using w

theorem G_eq (i j : Fin 88) : (G i j:ℝ) = moment i j*36000 := by
  have t (x y : Fin 22) (a b : Fin 4) : (basis x y a b:ℝ) = (pair x y a b:ℝ)*36000 := by
    by_cases e : key x = key y
    · rw [basis,pair,if_pos e,if_pos e,ortho]
      split_ifs <;> norm_num [adjacent_eq x y e] <;> ring
    · simp [basis,pair,e]
  exact t (index88.symm i).1 (index88.symm j).1 (index88.symm i).2 (index88.symm j).2

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
