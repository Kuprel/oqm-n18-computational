import N18.Radial.ChartFastLeast

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed

namespace Word


def interval (x : Word) : Interval := ⟨x.read.lo,x.read.hi⟩

def encode (X : Interval) := pack X.a X.b

theorem fits_ok {x : ℤ} (h : fits x = true) : (Int64.ofInt x).toInt = x := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Int64.toInt_ofInt_of_le h.1 h.2

@[simp] theorem pack_ok (x y : ℤ) : (pack x y).interval = ⟨x,y⟩ := by
  rw [pack]
  split
  · rename_i h
    obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ Interval.mk (fits_ok h) (fits_ok g)
  · rfl

@[simp] theorem encode_ok (X : Interval) : (encode X).interval = X :=
  pack_ok X.a X.b

variable {x y : Word}

theorem usable_ok (h : x.usable = true) :
    light x.lo = true ∧ light x.hi = true ∧ x.interval = ⟨x.lo.toInt,x.hi.toInt⟩ := by
  simp only [usable,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  exact ⟨h.1.2,h.2,by simp [interval,read,h.1.1]⟩

@[simp] theorem mul_ok (x y : Word) : (x.mul y).interval = x.interval.mul y.interval := by
  rw [mul]
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a,b,u⟩ := usable_ok h.1.1
    obtain ⟨c,d,v⟩ := usable_ok h.1.2
    rw [u,v]
    have p := (least_eq a b c d (fitsPair h.2)).1
    have q := top_eq a b c d (fitsPair h.2)
    simp only [interval,read,p,q,Interval.mul,up,down,unit]
  · rw [fallback,pack_ok]
    rfl

theorem light_add {a b : Int64} (ha : light a = true) (hb : light b = true) :
    (a+b).toInt = a.toInt+b.toInt := by
  rw [light_iff] at ha hb
  rw [Int64.toInt_add,Int.bmod_eq_of_le (by omega) (by omega)]

@[simp] theorem add_ok (x y : Word) : (x.add y).interval = x.interval.add y.interval := by
  rw [add]
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a,b,u⟩ := usable_ok h.1
    obtain ⟨c,d,v⟩ := usable_ok h.2
    rw [u,v]
    exact congrArg₂ Interval.mk (light_add a c) (light_add b d)
  · rw [pack_ok]
    rfl

@[simp] theorem opp_ok (x : Word) : x.opp.interval = x.interval.opp := by
  rw [opp]
  split
  · rename_i h
    obtain ⟨a,b,u⟩ := usable_ok h
    rw [u]
    exact congrArg₂ Interval.mk (light_neg b).1 (light_neg a).1
  · rw [pack_ok]
    rfl

end Word
end N18.Radial.Fast
