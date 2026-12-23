import N18.Radial.ChartFirstInlandMarkPart

namespace N18.Radial.TinyNative.Delta.Quick.Mark

open Bounds (price_ge price_le bound_le bound_ge ordinary pair_upper table_get table)

theorem fraction_eq (p : Prices) (b : Clip) :
    fraction p (Slopes.book p) (table p) b = ordinary (Slopes.book p) b := by
  rw [fraction]
  split
  · next i j h =>
    simp only [table_get]
    split
    · next z =>
      obtain ⟨hx,lx,hl,hm,hn,hi,hj⟩ := z
      split
      · next q =>
        have hv := price_ge (y := b.k.y) hx lx _ q.1
        have hw := price_ge (y := b.k.y) hx lx _ q.2
        have hu := bound_ge hm hn (q.1.trans (min_le_left _ _)) hv hw
        rw [ordinary,pair_upper p b h,cutAt,if_neg (not_lt.mpr (hl.trans hu)),if_pos hu]
      split
      · next q =>
        obtain ⟨h₁,h₂,hy,ly⟩ := q
        have ha := Int.le_sub_one_iff.mpr h₁
        have hb := Int.le_sub_one_iff.mpr h₂
        have hv := price_le hx lx hy ly _ ha
        have hw := price_le hx lx hy ly _ hb
        have hz : 0 ≤ b.l - 1 := (le_max_left _ _).trans ha
        have hu := Int.le_sub_one_iff.mp (bound_le i.2 j.2 hz hv hw)
        rw [ordinary,pair_upper p b h,cutAt,if_pos hu]
      split
      · next q =>
        have hu := paid_bound p b i j hx lx hm hn hi hj q
        rw [ordinary,pair_upper p b h,cutAt,if_neg (not_lt.mpr (hl.trans hu)),if_pos hu]
      rfl
    rfl
  rfl

theorem update_eq (p : Prices) :
    update p (Slopes.book p) (table p) = Rolling.update (Slopes.book p) := by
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

end N18.Radial.TinyNative.Delta.Quick.Mark
