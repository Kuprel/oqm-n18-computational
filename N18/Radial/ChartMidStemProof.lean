import N18.Radial.ChartMidStem
import N18.Radial.ChartMidTrunkFieldProof

namespace N18.Radial.Fast.ShortProduct.Stem

open Couplet (Chain Book)
open DirectPath (Leaf)

theorem safe {x y : Int64} (a : Small x) (b : Small y) :
    Bolt.light (Lanes.floor x y) = true := by
  rw [Bolt.light_eq,Lanes.floor_eq a b,Bolt.floor_eq,light_iff,(floor_ok a b).1]
  have h : |x.toInt*y.toInt| ≤ 281474976710656*281474976710656 := by
    rw [abs_mul]
    exact mul_le_mul a b (abs_nonneg _) (by decide)
  rw [abs_le] at h
  omega

theorem pair_safe {u v a b : Int64} (hu : Small u) (hv : Small v)
    (h : Compact.acceptable a b = true) :
    (Bolt.light (Lanes.floor (if (0:UInt64).toInt64 ≤ a then u else v) a) &&
      Bolt.light (-Lanes.floor (if b ≤ (0:UInt64).toInt64 then -u else -v) b)) = true := by
  have p : nearby ⟨a,b,none⟩ = true := by
    simp only [Compact.acceptable] at h
    simp only [← Bolt.nearby_eq,Bolt.nearby,Option.isNone_none,Bool.true_and,h]
  obtain ⟨_,ha,hb,_⟩ := near_bounds p
  refine Bool.and_eq_true_iff.mpr ⟨safe ?_ ha, (light_neg (safe ?_ hb)).2⟩
  · split <;> assumption
  · split
    · exact small_neg hu
    · exact small_neg hv

theorem loop_eq {u v : Int64} (hu : Small u) (hv : Small v)
    (a b c d : Int64) (q : Chain) :
    loop u v a b c d q = Couplet.loop u v a b c d q := by
  induction q generalizing a b c d with
  | stop => rfl
  | step m n r s p ih =>
    rw [loop,Couplet.loop]
    split
    · next h =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      simp only [pair_safe hu hv h₁,pair_safe hu hv h₂,Bool.and_self,if_true,ih]
    · rfl

theorem run_eq (p : Chain) (x : Word) (h : Fused.fixed x = true) :
    run p x = Couplet.run p x := by
  cases p with
  | stop => rfl
  | step m n r s p =>
    have z : ∀ t, Lanes.floor t 0 = 0 := by
      intro t
      simp [Lanes.floor,Lanes.low24,Lanes.high24]
    simp only [Fused.fixed,Bool.and_eq_true] at h
    obtain ⟨_,a,b,_⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans h.1.1.1)
    rw [run,loop_eq a b,Couplet.run,Couplet.loop]
    simp only [show (0:UInt64).toInt64 = 0 by rfl,show Compact.acceptable 0 0 = true by rfl,
      Bool.and_self,if_true,z,Int64.neg_zero,show Bolt.light 0 = true by rfl,Int64.add_zero]

theorem attempt_eq (p : Book) (neg : Bool) (k : Option Leaf) :
    attempt p neg k = Couplet.attempt p neg k := by
  cases k with
  | none => rfl
  | some e =>
    simp only [attempt,Couplet.attempt]
    split
    · next hk =>
      split
      · next h =>
        cases (Couplet.component p neg).get ⟨e.key,hk⟩ with
        | some q => exact run_eq _ _ h
        | none => rfl
      · rfl
    · rfl

theorem pair_eq : pair = Couplet.pair := by
  funext v a l neg r k z
  simp only [pair,Couplet.pair,attempt_eq]
  rfl

theorem value_eq : value = Couplet.value := by
  funext l neg r k z u s
  simp only [value,Couplet.value,pair_eq]

end N18.Radial.Fast.ShortProduct.Stem
