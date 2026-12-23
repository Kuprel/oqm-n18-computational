import N18.Radial.ChartMidSecantPrice
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

namespace N18.Radial.TinyNative.Delta.Quick.Slopes

def Coefficients.value (v : Coefficients) (x y : Int) :=
  v.a + x*v.b + y*v.slope x

theorem value_eq (v : Row Int) (x y : Int) :
    (coefficients v).value x y = pair x y v := by
  simp only [coefficients,Coefficients.value,Coefficients.slope,pair,sq]
  ring

theorem best_eq (v : Coefficients) (x y : Int) (h : x ≤ y) :
    v.best x y = max (v.value x x) (max (v.value x y) (v.value y y)) := by
  have d : 0 ≤ y-x := Int.sub_nonneg.mpr h
  have xx : v.a+x*(v.b+v.slope x) = v.value x x := by unfold Coefficients.value; ring
  have yy : v.a+y*(v.b+v.slope y) = v.value y y := by unfold Coefficients.value; ring
  have lo : v.value x y - v.value x x = (y-x)*v.slope x := by
    unfold Coefficients.value; ring
  have hi : v.value y y - v.value x y = (y-x)*v.slope y := by
    unfold Coefficients.value Coefficients.slope; ring
  have both : v.value y y - v.value x x = (y-x)*(v.slope x+v.slope y) := by
    unfold Coefficients.value Coefficients.slope; ring
  simp only [Coefficients.best,xx,yy]
  split
  · next u =>
    have a := mul_nonneg d u
    split
    · next w =>
      have b := mul_nonneg d w
      omega
    · next w =>
      have b := mul_nonpos_of_nonneg_of_nonpos d (le_of_not_ge w)
      change v.value x y = _
      omega
  · next u =>
    have a := mul_nonpos_of_nonneg_of_nonpos d (le_of_not_ge u)
    split
    · next w =>
      have b := mul_nonneg d w
      omega
    · next w =>
      have b := mul_nonpos_of_nonneg_of_nonpos d (le_of_not_ge w)
      omega

theorem price_eq (v : Row Int) (x y : Int) :
    priceAt x y (coefficients v) = price x y v := by
  unfold priceAt price
  split
  · next h => simp only [best_eq _ _ _ h,value_eq]
  · next h =>
    have sym : pair y x v = pair x y v := by unfold pair; ring
    rw [best_eq _ _ _ (le_of_not_ge h),value_eq,value_eq,value_eq,sym]
    omega

theorem upper_eq (b : Basis) (p : Prices) : upper b (book p) = b.upper p := by
  have h (i : Key) : (book p).get i = coefficients (p.get i) := by simp [book,Vector.get,Fin.cast]
  simp only [upper,h,price_eq,Basis.upper]

theorem prune_eq (p : Prices) (bs : List Clip) : prune p bs = Quick.prune p bs := by
  have eq (b : Clip) : cull b (book p) = b.cull p := by
    have h : cutAt b.l b.u b.f (upper b.k (book p)) = b.cut p := by rw [upper_eq]; rfl
    simp only [cull,Clip.cull,h]
  simp only [prune,Quick.prune,eq]

theorem runPeel_eq (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :
    runPeel t U n c bs = Quick.runPeel t U n c bs := by
  induction n generalizing c bs with
  | zero => rfl
  | succ n ih => simp only [runPeel,prune_eq,Quick.runPeel,ih]

theorem retainedClips_eq (x : Desk) (n : Nat) (bs : List Clip) :
    retainedClips x n bs = Quick.retainedClips x n bs :=
  runPeel_eq ..

end N18.Radial.TinyNative.Delta.Quick.Slopes
