import N18.Radial.ChartMidLimb
import N18.Radial.ChartFastInterval
import N18.Radial.ChartMidWideProduct

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


namespace Limb

def Stores (x : Int64) (a : ℤ) := small x = true → x.toInt = a

variable {x y : Int64} {a b : ℤ}

theorem bounds (h : small x) : -576460752303423488 < x.toInt ∧
    x.toInt < 576460752303423488 := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq,Int64.lt_iff_toInt_lt] at h
  exact h

theorem abs_ok (h : small x) :
    (absWord x).toNat = x.toInt.natAbs ∧ x.toInt.natAbs < 576460752303423488 := by
  have p := bounds h
  have t := (magnitude (x:=x) (light_iff.mpr (by omega))).1
  rw [abs_eq_max_neg] at t
  omega

theorem store (a : ℤ) : Stores (ofInt a) a := by
  unfold ofInt
  split
  · next h => exact fun _ => Word.fits_ok h
  · exact fun h => by contradiction

theorem Stores.resolve (e : Stores x a) : Limb.resolve x (fun _ => a) = a := by
  unfold Limb.resolve
  split
  · exact e ‹_›
  · rfl

theorem Stores.plus (e : Stores x a) (f : Stores y b) :
    Stores (Limb.plus x y) (a+b) := by
  unfold Limb.plus
  split
  · next h =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    rw [← e p,← f q]
    have u := bounds p
    have v := bounds q
    intro _
    rw [Int64.toInt_add,Int.bmod_eq_of_le (by omega) (by omega)]
  · exact fun h => by contradiction

theorem Stores.minus (e : Stores x a) (f : Stores y b) :
    Stores (Limb.minus x y) (a-b) := by
  unfold Limb.minus
  split
  · next h =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    rw [← e p,← f q]
    have u := bounds p
    have v := bounds q
    intro _
    rw [Int64.toInt_sub,Int.bmod_eq_of_le (by omega) (by omega)]
  · exact fun h => by contradiction

end Limb

end
end N18.Radial.MidCalc
