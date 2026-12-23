import N18.Radial.ChartMidTickets
import N18.Radial.ChartMidRollingSum

namespace N18.Radial.TinyNative.Delta.Quick.Ticks

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem density_eq (q : Bid) (a m f : ℚ) :
    density q a m f = q.density (a*m*f) := by
  unfold density
  split
  · next h =>
    dsimp only [Bid.density]
    rw [← Rat.floor_intCast_div_natCast]
    apply congrArg Neg.neg
    apply congrArg Int.floor
    have e : ((q.b-q.a).toNat : ℚ) = (q.b:ℚ)-q.a := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h),Int.cast_sub]
    push_cast
    rw [e]
    calc
      _ = -((a.num:ℚ)/a.den * ((m.num:ℚ)/m.den) * ((f.num:ℚ)/f.den)) *
          scale * scale / ((q.b:ℚ) - q.a) := by
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      _ = _ := by rw [Rat.num_div_den,Rat.num_div_den,Rat.num_div_den]
  · rfl

theorem emit_eq (q : Bid) (a m f : ℚ) (tail : List Event) :
    emit q a m f tail = q.entries (a*m*f) ++ tail := by
  simp only [emit,Bid.entries,mul_eq_zero,or_assoc,density_eq]
  split <;> rfl

theorem post_eq (q : Bid) (R : Row ℚ) (f : ℚ) (tail : Records)
    (cs : List (Key × ℚ)) (i : Axis) :
    entry (post q R f tail cs) i =
      q.entries (Envelope.height cs i.1 * R.get i.2.2 * f) ++ entry tail i := by
  induction cs with
  | nil => simp [post,Envelope.height,Bid.entries]
  | cons c cs ih =>
    rcases c with ⟨k,a⟩
    rw [post,Envelope.height,entry]
    change (((post q R f tail cs).set k.val (Vector.ofFn fun j =>
      emit q a (R.get j) f ((tail.get k).get j)) k.isLt)[i.1.val]).get i.2.2 = _
    rw [Vector.getElem_set]
    by_cases h : i.1 = k
    · simp [h,get_ofFn,entry,emit_eq]
    have hm : i.1.val ≠ k.val := mt Fin.ext h
    simp only [Ne.symm h,Ne.symm hm,↓reduceIte]
    exact ih

theorem append_eq (t : Block × Bid) (tail : Records) (i : Axis) :
    entry (append t tail) i = t.2.entries (t.1.mass i) ++ entry tail i := by
  rw [append,post_eq,Block.mass]
  split
  · next h => simp [h]
  · rfl

theorem entries_eq (ts : List (Block × Bid)) (i : Axis) :
    entry (entries ts) i = events ts i := by
  unfold entries events
  induction ts with
  | nil => simp [empty,entry,Vector.get]
  | cons t ts ih => rw [List.foldr_cons,append_eq,ih,List.flatMap_cons]

theorem sorted_eq (ts : List (Block × Bid)) :
    sorted ts = create fun i => (events ts i).mergeSort fun l r => l.p ≤ r.p := by
  simp only [sorted,entries_eq]

end N18.Radial.TinyNative.Delta.Quick.Ticks
