import N18.Radial.ChartMidEnclosure
import N18.Radial.ChartMidSphere

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


structure Quad (n : ℕ) where
  K : Rect n n
  b : V n
  c : ℝ

namespace Quad
variable {n k : ℕ} (P : Quad n)

def value (x : V n) := cross P.K x x + inner x P.b + P.c

def compose (U : Rect n k) : Quad k :=
  ⟨image P.K U,pull U P.b,P.c⟩

def zero (n : ℕ) : Quad n := ⟨0,0,0⟩

def add (Q : Quad n) : Quad n :=
  ⟨fun i j => P.K i j + Q.K i j,fun i => P.b i + Q.b i,P.c+Q.c⟩

def piece (G : Rect n n) (w : V n) (ε L a b t : ℝ) : Quad n :=
  ⟨fun i j => a * G i j,fun i => b * act G w i,
    t * cross G w w + Envelope.budget ε L a b t⟩

theorem compose_value (U : Rect n k) (x : V k) :
    (P.compose U).value x = P.value (act U x) := by
  simp only [value,compose,image_cross,← commute,inner_comm (act U x) P.b]

theorem zero_value (x : V n) : (zero n).value x = 0 := by
  simp [value,zero,cross,inner,act]

theorem add_value (Q : Quad n) (x : V n) :
    (P.add Q).value x = P.value x + Q.value x := by
  simp only [value,add,cross,inner,act,add_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem piece_value (G : Rect n n) (w x : V n) (ε L a b t : ℝ) :
    (piece G w ε L a b t).value x = Envelope.bill G x w ε L a b t := by
  have g : cross (fun i j => a * G i j) x x = a*cross G x x := by
    simp only [cross,inner,act,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h : inner x (fun i => b * act G w i) = b*cross G x w := by
    rw [cross,inner,inner,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [piece,value,Envelope.bill,g,h]
  ring

end Quad

end Moment
end
end N18.Interpolation.Shells
