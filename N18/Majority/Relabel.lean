import N18.Majority.Extraction
import N18.Majority.Small

/-! # Transporting the pair and price forms through a half turn -/
noncomputable section
namespace N18.Majority
open Harmonic (Dir total_nonneg)

def toFrame (s : Bool) (w : Quote) : Quote :=
  if s then fun k => ⟨(w k).a,-(w k).b,(w k).c⟩ else w

theorem frame_prices (b : ByteArray) (d : Dir) :
    toFrame d.flip (Packet.quoteAt b d.idx) = Fence.prices b d := rfl

theorem frame_mark (s : Bool) (w : Quote) :
    mark (toFrame s w) = flipVec s (mark w) := by
  funext i
  rcases i with ⟨k,(_|_),(_|_)⟩ <;> cases s <;> simp [toFrame,mark,flipVec,permute,Coeff.corner]

theorem permuted_sum (s : Bool) (f : Place → ℝ) : ∑ i, f (permute s i) = ∑ i, f i :=
  Equiv.sum_comp (⟨permute s,permute s,permute_perm s,permute_perm s⟩ : Equiv.Perm Place) f

@[simp] theorem rho_perm (s : Bool) (i : Place) : rho (permute s i) = rho i := rfl

theorem full_perm (v : Model) (q s : Bool) (i j : Place) :
    v.full q (permute s i) (permute s j) = v.full q i j := by
  have e (q : Bool) : v.mat q (permute s i) (permute s j) = v.mat q i j := by
    rcases i with ⟨i,(_|_),u⟩ <;> rcases j with ⟨j,(_|_),w⟩ <;> cases s <;> rfl
  cases q <;> simp only [Model.full,Bool.false_eq_true,↓reduceIte,coeff,augmented,e,rho_perm]

theorem pairing_flip (s : Bool) (x y : Vec) :
    pairing (flipVec s x) (flipVec s y) = pairing x y :=
  permuted_sum s (fun i => x i*y i)

theorem flip_twice (s : Bool) (x : Vec) : flipVec s (flipVec s x) = x := by
  funext i
  simp only [flipVec,permute_perm]

theorem frame_pairing (s : Bool) (w : Quote) (x : Vec) :
    pairing (mark w) (flipVec s x) = pairing (mark (toFrame s w)) x := by
  rw [frame_mark,← pairing_flip s (mark w) (flipVec s x),flip_twice]

theorem joint_flip (v : Model) (q s : Bool) (x y : Vec) :
    joint (v.full q) (flipVec s x) (flipVec s y) = joint (v.full q) x y := by
  unfold joint
  rw [← permuted_sum s (fun i => ∑ j, v.full q i j*x i*y j)]
  apply Fintype.sum_congr
  intro i
  rw [← permuted_sum s (fun j => v.full q (permute s i) j*x (permute s i)*y j)]
  simp only [full_perm,flipVec]

theorem main_flip (v : Model) (s : Bool) (x y : Vec) :
    main v (flipVec s x) (flipVec s y) = main v x y := by
  rw [main,joint_flip,joint_flip,main]

theorem unbilled {i : Place} (h : i ∉ billed) :
    ¬(0 < i.1.val ∧ i.1.val < 13) ∧ rho i = 0 := by
  have e : ¬ (0 < i.1.val ∧ i.1.val < 13) := fun k =>
    h (by simp [billed,northPlaces,in_indices,k.2,k.1.ne'])
  refine ⟨e,?_⟩
  unfold rho reserveN
  split
  · next k =>
      have a : i.1.val = 0 := by omega
      have b : i.1 = 0 := Fin.ext a
      simp [b,knotN]
  · simp

theorem unpaid_fee {g : Spec} {b : String} {j : ℕ} {i : Place}
    (h : feeZero g b = true) (hj : j < g.tilts.length) (hi : i ∉ billed) :
    mark (Packet.quoteAt b.toUTF8 j) i = 0 := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj)) i.1
    (List.mem_finRange _)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  obtain ⟨p,q,r⟩ := a.resolve_left (unbilled hi).1
  simp only [mark,Coeff.corner,p,q,r]
  simp

theorem unpaid_row {v : Model} (a : blank v = true) {i : Place} (hi : i ∉ billed)
    (x y : Vec) : rowHit v x y i = 0 := by
  have b := indices_all a i
  simp only [Bool.or_eq_true,decide_eq_true_eq] at b
  have e (j : Place) := of_decide_eq_true (indices_all (b.resolve_left (unbilled hi).1) j)
  simp [rowHit,pairing,Model.full,augmented,coeff,fun j => (e j).1,fun j => (e j).2,
    (unbilled hi).2]

theorem inside_nn {xs : List Strip} (h : Safe xs) (i : Place) : 0 ≤ inside xs i := by
  rw [inside_eq]
  exact total_nonneg xs fun b hb => mul_nonneg (total_nonneg b.points fun p hp =>
    mul_nonneg (mul_nonneg ((h b hb).good p hp |>.nn _) (b.z.hat_nn _))
      (sub_nonneg.mpr ((h b hb).good p hp).le)) b.scale_nn

#print axioms unpaid_row
#print axioms main_flip
end N18.Majority
