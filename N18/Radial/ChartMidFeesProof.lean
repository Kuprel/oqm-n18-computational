import N18.Radial.ChartMidFees
import N18.Radial.ChartMidOutlineProof

namespace N18.Radial.TinyNative.Delta.Quick.Fees
open N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem post_eq (R : Row ℚ) (f : ℚ) (tail : Values) (cs : List (Key × ℚ)) (i : Axis) :
    entry (post R f tail cs) i = Envelope.height cs i.1 * R.get i.2.2 * f + entry tail i := by
  induction cs with
  | nil => simp [post,Envelope.height]
  | cons c cs ih =>
    rcases c with ⟨k,a⟩
    rw [post,Envelope.height,entry]
    change (((post R f tail cs).set k.val (Vector.ofFn fun j =>
      a*R.get j*f+((tail.get k).get j)) k.isLt)[i.1.val]).get i.2.2 = _
    rw [Vector.getElem_set]
    by_cases h : i.1 = k
    · simp [h,get_ofFn,entry]
    have hm : i.1.val ≠ k.val := mt Fin.ext h
    simp only [Ne.symm h,Ne.symm hm,↓reduceIte]
    exact ih

theorem push_eq (b : Block) (tail : Values) (i : Axis) :
    entry (push b tail) i = b.mass i + entry tail i := by
  rw [push,post_eq,Block.mass]
  split
  · next h => simp [h]
  · rfl

theorem totals_eq (bs : List Block) (i : Axis) :
    entry (totals bs) i = entry (Delta.totals bs) i := by
  simp only [totals,Delta.totals,entry,create,get_ofFn]
  change entry (bs.foldr push empty) i = (bs.map fun b => b.mass i).sum
  induction bs with
  | nil => simp [empty,entry,Vector.get]
  | cons b bs ih => rw [List.foldr_cons,push_eq,ih,List.map_cons,List.sum_cons]

theorem mask_eq (D : Key → Node) (g : Base) (b : BandData) (l u f : ℚ) :
    (if f = u then (sweepAt g b l u).mask D g b l u else (sweepAt g b l f).mask D g b l f) =
      exposure D g b l f := by
  split
  · next e => rw [e]; rfl
  · rfl

theorem ridge_eq (g : Base) (b : BandData) (l u : ℚ) :
    ridge g (fixed g) b (b.shift l u) (sweepAt g b l u) = Delta.ridge g b l u := rfl

theorem loss_eq (D : Key → Node) (g : Base) (b : BandData) (l u : ℚ) :
    loss (Outline.family D) g (fixed g) b l u = cutLoss D g b l u := by
  have h : project g b.a.lon (b.shift l u) = sweepAt g b l u := rfl
  by_cases e : b.north = true
  · simp [loss,cutLoss,firstY,e]
  simp only [loss,e,Bool.false_eq_true,↓reduceIte,h,ridge_eq,Outline.mask_eq,mask_eq,cutLoss,firstY]

theorem chargeFor_eq (x : Desk) (ts : List Parcel) :
    chargeFor x ts = Quick.chargeFor x ts := by
  simp only [chargeFor,Quick.chargeFor,loss_eq,contract,totals_eq]

end N18.Radial.TinyNative.Delta.Quick.Fees
