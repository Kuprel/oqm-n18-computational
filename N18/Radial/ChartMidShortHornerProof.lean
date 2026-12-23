import N18.Radial.ChartMidShortHorner
import N18.Radial.ChartMidShopFieldProof

namespace N18.Radial.Fast.ShortProduct.ShortHorner

open Couplet (Chain Book)
open DirectPath (Leaf)
set_option maxHeartbeats 1100000

def Within (x : Int64) := |x.toInt| ≤ 2199023255552
def Early (y : Int64) := |y.toInt| ≤ 4194303

theorem short_shift (x : Int64) :
    (x >>> (41:UInt64).toInt64).toInt = x.toInt / 2199023255552 := by
  rw [← Int64.toInt_toBitVec,Int64.toBitVec_shiftRight,
    BitVec.toInt_sshiftRight',Int64.toInt_toBitVec,Int.shiftRight_eq_div_pow]
  rfl

theorem step_eq {x y : Int64} (h : Within x) (k : Early y) :
    step x y = Lanes.floor x y := by
  have a : Small x := le_trans h (by decide)
  have b : Small y := le_trans k (by decide)
  have c : |x.toInt*y.toInt| ≤ 2199023255552*4194303 := by
    rw [abs_mul]
    exact mul_le_mul h k (abs_nonneg _) (by decide)
  rw [abs_le] at c
  apply Int64.toInt_inj.mp
  rw [step,short_shift,Int64.toInt_mul,Int.bmod_eq_of_le (by omega) (by omega),
    Lanes.floor_eq a b,Bolt.floor_eq,(floor_ok a b).1]

theorem tight_ok {a b : Int64} (h : tight a b = true) :
    Early a ∧ Early b ∧ Compact.acceptable a b = true := by
  simp only [tight,Bool.and_eq_true,decide_eq_true_eq,Int64.le_iff_toInt_le] at h
  change (-4194303 ≤ a.toInt ∧ a.toInt ≤ b.toInt) ∧ b.toInt ≤ 4194303 at h
  simp only [Early,abs_le,Compact.acceptable,Bool.and_eq_true,decide_eq_true_eq,Int64.le_iff_toInt_le]
  change _ ∧ _ ∧ (-281474976710656 ≤ a.toInt ∧ a.toInt ≤ b.toInt) ∧ b.toInt ≤ 281474976710656
  omega

theorem flip {x : Int64} (h : Within x) : Within (-x) := by
  have a : Small x := le_trans h (by decide)
  rw [Within,(light_neg (small_light a)).1,abs_neg]
  exact h

theorem loop_eq {u v : Int64} (hu : Within u) (hv : Within v)
    (a b c d : Int64) (q : Chain) :
    loop u v a b c d q = Stem.loop u v a b c d q := by
  induction q generalizing a b c d with
  | stop => rfl
  | step m n r s p ih =>
    rw [loop]
    split
    · next h =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨a₁,b₁,g₁⟩ := tight_ok h₁
      obtain ⟨c₁,d₁,g₂⟩ := tight_ok h₂
      have w (j : Prop) [Decidable j] : Within (if j then u else v) := by split <;> assumption
      have z (j : Prop) [Decidable j] : Within (if j then -u else -v) := by
        split
        · exact flip hu
        · exact flip hv
      rw [Stem.loop]
      simp only [g₁,g₂,Bool.and_self,if_true,ih,step_eq (w _) a₁,step_eq (z _) b₁,
        step_eq (w _) c₁,step_eq (z _) d₁]
    · rfl

theorem run_eq (p : Chain) (x : Word) : run p x = Stem.run p x := by
  rw [run.eq_def]
  split
  · next h =>
    simp only [bounded,Bool.and_eq_true,decide_eq_true_eq,Int64.le_iff_toInt_le] at h
    change (0 ≤ x.lo.toInt ∧ x.lo.toInt ≤ x.hi.toInt) ∧ x.hi.toInt ≤ 2199023255552 at h
    have a : Within x.lo := by rw [Within,abs_le]; omega
    have b : Within x.hi := by rw [Within,abs_le]; omega
    cases p <;> simp only [Stem.run,loop_eq a b]
  · rfl

theorem attempt_eq : attempt = Stem.attempt := by
  funext z neg k
  simp only [attempt,run_eq,Stem.attempt]
  rfl

theorem pair_eq : pair = Stem.pair := by
  funext v a l neg r k z
  simp only [pair,attempt_eq,Stem.pair]
  rfl

theorem value_eq : value = Stem.value := by
  funext l neg r k z u s
  simp only [value,pair_eq,Stem.value]

end N18.Radial.Fast.ShortProduct.ShortHorner
