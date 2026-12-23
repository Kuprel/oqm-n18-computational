import N18.Radial.ChartFirstInlandTwin
import N18.Radial.ChartFirstInlandHalfPair

namespace N18.Radial.TinyNative.Twin
open Delta
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_eq)

theorem chord_eq (r a b : ℚ) : chord r a b = Cap.chord r a b := by
  by_cases h : a = b
  · subst b
    simp only [chord,if_true,Cap.chord]
    ring
  simp only [chord,if_neg h]

theorem adjust_eq (a b : ℚ) (i j : Axis) : adjust a b i j = Orbit.adjust a b i j := by
  by_cases h : a = b
  · subst b
    simp only [adjust,if_true,Orbit.adjust,sub_self,max_self,zero_div,zero_mul,add_zero]
    ring
  simp only [adjust,if_neg h]

theorem coeff_eq (c : Coeff) (i j : Slot) : applyCoeff c i j = c.apply i j := by
  by_cases hz : c.linear = 0 ∧ c.square = 0
  · simp [applyCoeff,Coeff.apply,hz.1,hz.2]
  rcases i with ⟨p,x⟩
  rcases j with ⟨q,y⟩
  fin_cases x <;> fin_cases y <;> norm_num [applyCoeff,hz,Coeff.apply]

theorem lookup_eq (a : List Patch) : lookup (Thin.rows a) = (matrixCache a).read := by
  funext i j
  simp only [lookup,coeff_eq,Thin.rows_eq,Index.read,matrixCache,get_eq]

theorem read (a b : List Patch) (l u : ℚ) (i j : Axis) :
    ((store a b l u).get i).get j =
    cell (matrixCache a).read (matrixCache b).read l u i j := by
  simp only [store,Thin.half_eq,get_eq,lookup_eq]
  all_goals rfl

theorem low (a b : List Patch) (l u : ℚ) :
    (pair (store a b l u)).low = Orbit.clip (matrixCache a).read (matrixCache b).read l l := by
  simp only [pair,Thin.half_eq,Orbit.clip,max_self]
  apply congrArg tabulate
  funext i
  apply congrArg tabulate
  funext j
  simp only [read,cell,chord_eq,adjust_eq,Orbit.value]
  all_goals rfl

theorem high (a b : List Patch) (l u : ℚ) :
    (pair (store a b l u)).high = Orbit.clip (matrixCache a).read (matrixCache b).read u u := by
  simp only [pair,Thin.half_eq,Orbit.clip,max_self]
  apply congrArg tabulate
  funext i
  apply congrArg tabulate
  funext j
  simp only [read,cell,chord_eq,adjust_eq,Orbit.value]
  all_goals rfl

theorem orbit (a b : List Patch) (l u : ℚ) :
    (pair (store a b l u)).full = Orbit.clip (matrixCache a).read (matrixCache b).read l u := by
  let m := pair (store a b l u)
  change Thin.hull m.low m.high = _
  rw [show m.low = _ from low a b l u,show m.high = _ from high a b l u,Thin.orbitHull]

end N18.Radial.TinyNative.Twin
