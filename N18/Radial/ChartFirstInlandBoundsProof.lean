import N18.Radial.ChartFirstInlandPrices

namespace N18.Radial.TinyNative.Delta.Quick.Bounds

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge)

set_option maxHeartbeats 600000

theorem fraction_eq (p : Prices) (b : Clip) :
    fraction (Slopes.book p) (table p) b = ordinary (Slopes.book p) b := by
  rw [fraction]
  split
  · next i j h =>
    simp only [table_get]
    split
    · next z =>
      obtain ⟨hx,lx,hy,ly⟩ := z
      split
      · next q =>
        have hi := Int.le_sub_one_iff.mpr q.1
        have hj := Int.le_sub_one_iff.mpr q.2
        have hv := price_le hx lx hy ly _ hi
        have hw := price_le hx lx hy ly _ hj
        have hn : 0 ≤ b.l - 1 := (le_max_left _ _).trans hi
        have hu := Int.le_sub_one_iff.mp (bound_le i.2 j.2 hn hv hw)
        rw [ordinary,pair_upper p b h,cutAt,if_pos hu]
      split
      · next q =>
        obtain ⟨hi,hj,hl,hm,hn⟩ := q
        have hv := price_ge (y := b.k.y) hx lx _ hi
        have hw := price_ge (y := b.k.y) hx lx _ hj
        have hu := bound_ge hm hn (hi.trans (min_le_left _ _)) hv hw
        rw [ordinary,pair_upper p b h,cutAt,if_neg (not_lt.mpr (hl.trans hu)),if_pos hu]
      rfl
    rfl
  rfl

theorem update_eq (p : Prices) :
    update (Slopes.book p) (table p) = Rolling.update (Slopes.book p) := by
  funext d b
  simp only [update,fraction_eq,ordinary,Rolling.update]

theorem advance_eq (m p : Prices) (bs : List Clip) :
    advance m p bs = Rolling.advance m p bs := by
  rw [advance,update_eq]
  rfl

theorem loop_eq (t : Vec) (U : Cells) (n : Nat) (c : Values)
    (bs : List Clip) (y : Prices) (next : Values → Incremental.Journal) :
    loop t U n c bs y next = Incremental.loop t U n c bs y next := by
  induction n generalizing c bs y next with
  | zero => rfl
  | succ n ih => simp only [loop,Incremental.loop,advance_eq,ih]

theorem retainedClips_eq (x : Desk) (n : Nat) (bs : List Clip) :
    retainedClips x n bs = Quick.retainedClips x n bs := by
  rw [← Incremental.retainedClips_eq]
  exact loop_eq ..

end N18.Radial.TinyNative.Delta.Quick.Bounds
