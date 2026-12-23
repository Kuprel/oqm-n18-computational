import N18.Radial.ChartMidResponse

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k m : ℕ}

def shift (P : Rect n (k+1)) (p : V n) : Rect n (k+1) :=
  fun i j => P i j + head (p i) 0 j

theorem shift_act (P : Rect n (k+1)) (p : V n) (u : V k) :
    act (shift P p) (head 1 u) = act P (head 1 u) + p := by
  unfold shift
  rw [plus_act P (fun i => head (p i) 0)]
  funext i
  rw [Pi.add_apply,Pi.add_apply,action p (fun _ => (0 : V k))]
  simp [act,inner]

def augment (dual : Bool) (B : Rect n (k+1)) : Rect (n+1) (k+1) :=
  Fin.cons (head (if dual then 1 else -1) 0) B

theorem augment_eval (dual : Bool) (B : Rect n (k+1)) (x : V n) (h : ℝ) (u : V k) :
    inner (head h x) (act (augment dual B) (head 1 u)) =
      inner x (act B (head 1 u)) + (if dual then h else -h) := by
  rw [inner,Fin.sum_univ_succ]
  have z : act (augment dual B) (head 1 u) 0 = if dual then 1 else -1 := by
    rw [act,augment,Fin.cons_zero,head_dot]
    simp [head,tail,inner]
  rw [z]
  cases dual <;> simp [head,act,inner,augment] <;> ring

namespace Split
variable (F : Split n k m)

def offset (dual : Bool) (z : V n) (t : ℝ) : V n := F.oriented dual z
  (fun i => act F.K F.b i + F.p*F.q i + (t - inner F.b F.q)*F.l i)

def affine (dual : Bool) (z : V n) (t a : ℝ) (Y : Rect m (k+1)) :=
  shift (F.response a Y) (F.offset dual z t)

theorem affine_act (dual : Bool) (z : V n) (t a : ℝ) (Y : Rect m (k+1)) (u : V k) :
    act (F.affine dual z t a Y) (head 1 u) =
      F.oriented dual z (F.price t a u (act Y (head 1 u))) := by
  rw [affine,shift_act,response_act]
  funext i
  cases dual <;> simp [price,offset,oriented] <;> ring

end Split

end Moment
end
end N18.Interpolation.Shells
