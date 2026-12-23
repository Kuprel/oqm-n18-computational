import N18.Radial.DataSigns

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


def negAxis (v : Direction) : Direction := ⟨-v.x,-v.y,-v.z,by simpa using v.unit⟩

@[simp] theorem dot_neg (w v : Direction) : dot w (negAxis v) = -dot w v := by
  simp only [dot,negAxis]
  ring

structure OddFields (S : Shape) : Prop where
  first : ∀ w v, S.first w (negAxis v) = -S.first w v
  second : ∀ w v, S.second w (negAxis v) = -S.second w v

namespace Data
open Power

def parity (d : Data) : Bool :=
  eq (compose [0,-1] d.K) (Power.scale (-1) d.K) &&
  eq (compose [0,-1] d.L) d.L &&
  eq (compose [0,-1] d.R) (Power.scale (-1) d.R) &&
  eq (compose [0,-1] d.U) (Power.scale (-1) d.U) &&
  eq (compose [0,-1] d.V) d.V

theorem eval_flip {p q : P} (h : eq (compose [0,-1] p) q = true) (x : ℝ) :
    val (-x) p = val x q := by
  have he := same x h
  rw [val_compose,val_line,Rat.cast_zero,Rat.cast_neg,Rat.cast_one,zero_add,mul_neg_one] at he
  exact he

theorem odd_eval {p : P} (h : eq (compose [0,-1] p) (Power.scale (-1) p) = true) (x : ℝ) :
    val (-x) p = -val x p := by
  rw [eval_flip h,val_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul]

theorem odd_fields {d : Data} (h : d.Signs) (hp : d.parity = true) :
    OddFields (d.model h) := by
  simp only [parity,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩ := hp
  constructor
  · intro w v
    simp only [Shape.first,model,dot_neg,odd_eval c,odd_eval e,eval_flip f]
    change _-(_+(-v.z-_) * _) = _
    ring
  · intro w v
    simp only [Shape.second,model,dot_neg,odd_eval a,eval_flip b]
    change _ + -v.z * _ = _
    ring

end Data

end
end N18.Interpolation.LabelLaw.Ball
