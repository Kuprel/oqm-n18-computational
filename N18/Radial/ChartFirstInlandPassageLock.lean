import N18.Radial.ChartFirstInlandPassage
import N18.Radial.ChartFirstInlandHullProof

namespace N18.Radial.TinyNative.Delta.Quick.Passage

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

open Mark (blend width)

variable {q p : Prices}

theorem supported (hp : supports q p = true) (k : Key) (j : Fin 3) :
    0 ≤ (p.get k).get j ∧ (q.get k).get j ≤ (p.get k).get j :=
  of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hp k (List.mem_finRange _)) j (List.mem_finRange _))

theorem minimum_nn (hp : supports q p = true) (k : Key) :
    0 ≤ (Bounds.limits (p.get k)).lo := by
  change (0:ℤ) ≤ min (100*radix) _
  exact le_min (by decide) (le_min (supported hp k 0).1
    (le_min (supported hp k 1).1 (supported hp k 2).1))

theorem dot_lower (hp : supports q p = true) (k : Key) (x y : ℕ) :
    Mark.dot x y (q.get k) ≤ Mark.dot x y (p.get k) := by
  have h (j : Fin 3) : ((q.get k).get j).toNat ≤ ((p.get k).get j).toNat :=
    Int.toNat_le_toNat (supported hp k j).2
  apply min_le_min le_rfl
  exact Nat.div_le_div_right (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (h 0)) (Nat.mul_le_mul_left _ (h 1))) (Nat.mul_le_mul_left _ (h 2)))

theorem dot_price (hp : supports q p = true) (k : Key) {x : ℤ} (hx : 0 ≤ x) (lx : x ≤ radix)
    (z : ℤ) :
    (Mark.dot (Mark.first x) (Mark.last x) (q.get k):ℤ)*sq ≤ price x z (p.get k) := by
  exact le_trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (dot_lower hp k _ _)) (by decide))
    (Mark.dot_le hx lx z _ (minimum_nn hp k))

theorem paid_bound (hp : supports q p = true) (b : Clip) (i j : Key × ℤ)
    (hx : 0 ≤ b.k.x) (lx : b.k.x ≤ radix) (hm : 0 ≤ i.2) (hn : 0 ≤ j.2)
    (hq : Mark.paid q b i j = true) :
    b.u ≤ upDiv (budget [(i.2,price b.k.x b.k.y (p.get i.1)),
        (j.2,price b.k.x b.k.y (p.get j.1))]) cube := by
  let u := Mark.dot (Mark.first b.k.x) (Mark.last b.k.x) (q.get i.1)
  let v := Mark.dot (Mark.first b.k.x) (Mark.last b.k.x) (q.get j.1)
  have ht := dot_price hp i.1 hx lx b.k.y
  have hs := dot_price hp j.1 hx lx b.k.y
  have h : width*b.u.toNat ≤ blend u v i.2 j.2 := of_decide_eq_true hq
  rw [blend] at h
  split at h
  · next e => exact Mark.part_bound hm hn ht hs (Mark.dot_cap ..) e h
  · next e =>
    rw [Mark.flip_budget]
    exact Mark.part_bound hn hm hs ht (Mark.dot_cap ..) (le_of_not_ge e) h

theorem steady (hp : supports q p = true) {b : Clip} (hb : sure q b = true) (d : Rolling.Stage) :
    Mark.update p (Slopes.book p) (Bounds.table p) d b = ⟨d.total,b::d.out⟩ := by
  rw [sure] at hb
  split at hb
  · next i j ij =>
    obtain ⟨a,h⟩ := (Bool.and_eq_true ..).mp hb
    obtain ⟨hl,hm,hn,hf,hx,lx⟩ := of_decide_eq_true a
    have hu := paid_bound hp b i j hx lx hm hn h
    rw [Mark.update_eq,Rolling.update]
    simp only [Bounds.pair_upper p b ij,cutAt,if_neg (not_lt.mpr (hl.trans hu)),if_pos hu,
      if_pos hf,if_true]
  contradiction

end N18.Radial.TinyNative.Delta.Quick.Passage
