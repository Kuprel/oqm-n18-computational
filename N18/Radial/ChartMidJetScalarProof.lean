import N18.Radial.ChartMidJetScalar
import N18.Radial.ChartFirstJetCacheProof

namespace N18.Radial.Fast.ShortProduct.Lanes

theorem high_ok (x : Int64) : (high24 x).toInt = x.toInt / 16777216 := by
  rw [high24,← Int64.toInt_toBitVec,Int64.toBitVec_shiftRight,
    BitVec.toInt_sshiftRight',Int64.toInt_toBitVec,Int.shiftRight_eq_div_pow]
  rfl

theorem shift_ok (x : Int64) :
    (x >>> (17:UInt64).toInt64).toInt = x.toInt / 131072 := by
  rw [← Int64.toInt_toBitVec,Int64.toBitVec_shiftRight,
    BitVec.toInt_sshiftRight',Int64.toInt_toBitVec,Int.shiftRight_eq_div_pow]
  rfl

def Fits (x : Int64) : Prop := |x.toInt| ≤ 16777216

theorem fit_hi {x : Int64} (h : Small x) : Fits (high24 x) := by
  rw [Small,abs_le] at h
  rw [Fits,high_ok,abs_le]
  omega

private theorem prod_ok {x y : Int64} (h : Fits x) (k : Fits y) :
    (x*y).toInt = x.toInt*y.toInt ∧
      |x.toInt*y.toInt| ≤ 281474976710656 := by
  have u : |x.toInt*y.toInt| ≤ 281474976710656 := by
    rw [abs_mul]
    exact mul_le_mul h k (abs_nonneg _) (by decide)
  refine ⟨?_,u⟩
  rw [abs_le] at u
  rw [Int64.toInt_mul,Int.bmod_eq_of_le (by omega) (by omega)]

theorem low_ok {x : Int64} (h : Small x) :
    (low24 x).toInt = x.toInt - (high24 x).toInt*16777216 := by
  have e := (prod_ok (fit_hi h) (show Fits (16777216:UInt64).toInt64 by unfold Fits; decide)).1
  rw [show (16777216:UInt64).toInt64.toInt = 16777216 by rfl] at e
  rw [low24,Int64.toInt_sub,e,high_ok]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem fit_lo {x : Int64} (h : Small x) : Fits (low24 x) := by
  rw [Fits,low_ok h,high_ok,abs_le]
  omega

theorem lane_ok (a b c d : Int64) (ha : Fits a) (hb : Fits b) (hc : Fits c) (hd : Fits d) :
    (a*c*(128:UInt64).toInt64 + ((a*d + c*b + high24 (b*d)) >>> (17:UInt64).toInt64)).toInt =
      a.toInt*c.toInt*128 + (a.toInt*d.toInt + c.toInt*b.toInt + b.toInt*d.toInt/16777216)/131072 := by
  obtain ⟨e₁,h₁⟩ := prod_ok ha hc
  obtain ⟨e₂,h₂⟩ := prod_ok ha hd
  obtain ⟨e₃,h₃⟩ := prod_ok hc hb
  obtain ⟨e₄,h₄⟩ := prod_ok hb hd
  rw [abs_le] at h₁ h₂ h₃ h₄
  have u : (a*c*(128:UInt64).toInt64).toInt = a.toInt*c.toInt*128 := by
    rw [Int64.toInt_mul,e₁,show (128:UInt64).toInt64.toInt = 128 by rfl,
      Int.bmod_eq_of_le (by omega) (by omega)]
  have v : (a*d+c*b).toInt = a.toInt*d.toInt + c.toInt*b.toInt := by
    rw [Int64.toInt_add,e₂,e₃,Int.bmod_eq_of_le (by omega) (by omega)]
  have w : (a*d+c*b+high24 (b*d)).toInt =
      a.toInt*d.toInt + c.toInt*b.toInt + b.toInt*d.toInt/16777216 := by
    rw [Int64.toInt_add,v,high_ok,e₄,Int.bmod_eq_of_le (by omega) (by omega)]
  rw [Int64.toInt_add,u,shift_ok,w,Int.bmod_eq_of_le (by omega) (by omega)]

theorem lane_arith (a b c d : ℤ) :
    a*c*128 + (a*d+c*b+b*d/16777216)/131072 =
      ((a*16777216+b)*(c*16777216+d))/2199023255552 := by
  rw [show (a*16777216+b)*(c*16777216+d) =
    a*c*281474976710656 + (a*d+c*b)*16777216 + b*d by ring]
  omega

theorem floor_eq {x y : Int64} (h : Small x) (k : Small y) : floor x y = Bolt.floor x y := by
  apply Int64.toInt_inj.mp
  rw [floor,lane_ok _ _ _ _ (fit_hi h) (fit_lo h) (fit_hi k) (fit_lo k),lane_arith,
    low_ok h,low_ok k,Bolt.floor_eq,(ShortProduct.floor_ok h k).1]
  ring_nf

end N18.Radial.Fast.ShortProduct.Lanes
