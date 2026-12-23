import N18.Radial.PowerList

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Power

def sphere : P := [1,0,-1]

theorem val_sphere (x : ℝ) : val x sphere = 1-x^2 := by
  simp [sphere,val]
  ring

def term (k : Bool) (n j : ℕ) : P :=
  if j%2 = 0 then
    scale (gain k n j) (shift (n-j) (pow sphere (j/2)))
  else []

theorem term_eval (k : Bool) (n j : ℕ) (s t : ℝ) (hs : s^2+t^2=1) :
    val t (term k n j) = (gain k n j:ℝ)*s^j*t^(n-j) := by
  unfold term
  split
  · rename_i h
    have hx : 1-t^2 = s^2 := by linarith only [hs]
    rw [val_scale,val_shift,val_pow,val_sphere,hx,← pow_mul,
      show 2*(j/2) = j by omega]
    ring
  · rename_i h
    have h0 : cosine j = 0 := by
      conv_lhs => rw [show j = 2*(j/2)+1 by omega]
      exact cosine_odd _
    simp [val,gain,mixed,h0]

def accumulate (a : ℕ → P) : ℕ → P
  | 0 => []
  | d+1 => add (accumulate a d) (a d)

theorem val_acc (t : ℝ) (a : ℕ → P) (n : ℕ) :
    val t (accumulate a n) = ∑ j ∈ Finset.range n, val t (a j) := by
  induction n with
  | zero => simp [accumulate,val]
  | succ n ih => rw [accumulate,val_add,ih,Finset.sum_range_succ]

def projected (k : Bool) (n : ℕ) := accumulate (term k n) (n+1)

theorem projected_eval (k : Bool) (n : ℕ) (s t : ℝ) (hs : s^2+t^2=1) :
    val t (projected k n) = test k n s t := by
  rw [projected,val_acc,test_expansion]
  exact Finset.sum_congr rfl (fun j _ => term_eval k n j s t hs)

def image (k : Bool) : ℕ → P → P
  | _,[] => []
  | n,a::p => if a = 0 then image k (n+1) p
    else add (scale a (projected k n)) (image k (n+1) p)

theorem image_step (k : Bool) (t : ℝ) (n : ℕ) (a : ℚ) (p : P) :
    val t (image k n (a::p)) =
    (a:ℝ)*val t (projected k n) + val t (image k (n+1) p) := by
  by_cases h : a = 0
  · simp [image,h]
  · rw [image,if_neg h,val_add,val_scale]

end Power

end
end N18.Interpolation.LabelLaw.Ball
