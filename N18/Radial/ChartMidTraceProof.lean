import N18.Radial.ChartMidTrace
import N18.Radial.ChartMidSafeProduct

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


namespace Limb

def Holds (p : Terms4) (s : Track) :=
  Stores p.a s.pole ∧ Stores p.b s.tangent ∧
  Stores p.c s.ring ∧ Stores p.d s.tilt

theorem zero_stores : Stores 0 0 := fun _ => rfl

theorem combine_ok {u : Int64} {a : ℤ} (e : Stores u a) (q : Track)
    {r : Terms4} {s : Track} (h : Holds r s) :
    Holds (step (compress q) r u) (combine q s a) :=
  ⟨((store _).times e).plus h.1,((store _).times e).plus h.2.1,
    ((store _).times e).plus h.2.2.1,((store _).times e).plus h.2.2.2⟩

theorem trace_ok {x u v : Int64} {y a b : ℤ}
    (h : Stores x y) (l : List Track) (e : Stores u a) (f : Stores v b) :
    Holds (trace x (l.map compress) u v) (accumulate y l a b) := by
  induction l generalizing u v a b with
  | nil => exact ⟨zero_stores,zero_stores,zero_stores,zero_stores⟩
  | cons q l ih =>
    rw [List.map_cons,trace,accumulate,two_mul]
    have t := h.times f
    exact combine_ok e q (ih f ((t.plus t).minus e))

theorem Holds.correct {p : Terms4} {s : Track} (h : Holds p s) :
    recover p (fun _ => s) = s := by
  unfold recover
  split
  · next e =>
    simp only [Bool.and_eq_true] at e
    rw [h.1 e.1.1.1,h.2.1 e.1.1.2,h.2.2.1 e.1.2,h.2.2.2 e.2]
  · rfl

theorem feed_eq (a : Axis) (x : ℤ) :
    feed (prepare a) x = sample a.data x :=
  (trace_ok (store (clamp x)) a.data (show Stores 144115188075855872 unit from
    fun _ => rfl) (store (clamp x))).correct

theorem probe_eq (a b : Axis) (x y : Circle) :
    probe (prepare a) (prepare b) x y = atAngles a b x y := by
  simp only [probe,Prepared.point,feed_eq]
  rfl

theorem sampleGrid_eq {n : ℕ} (a b : Axis) (x y : Knots n Circle) :
    sampleGrid (prepare a) (prepare b) x y = tabulate a b x y := by
  simp only [sampleGrid,probe_eq,tabulate]

end Limb

end
end N18.Radial.MidCalc
