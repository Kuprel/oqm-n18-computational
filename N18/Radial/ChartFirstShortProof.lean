import N18.Radial.ChartFirstShortFloor

namespace N18.Radial.Fast.ShortProduct
open N18.Interpolation.LabelLaw.Ball.Chart.Fixed

theorem repr_light (w : Word) (h : w.raw.isNone = true) : Word.encode w.interval = w := by
  have fits (a : Int64) : Word.fits a.toInt = true := by
    simp only [Word.fits,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨a.le_toInt,a.toInt_lt⟩
  have pack (a : Int64) : Int64.ofInt a.toInt = a :=
    Int64.toInt_inj.mp (Word.fits_ok (fits a))
  rcases w with ⟨a,b,u⟩
  change u.isNone = true at h
  rw [Option.isNone_iff_eq_none] at h
  subst u
  change Word.pack a.toInt b.toInt = _
  simp only [Word.pack,fits,Bool.and_self,if_true,pack]

theorem repr_prod (x y : Word) : Word.encode (x.prod y).interval = x.prod y := by
  rw [Word.prod]
  split
  · exact repr_light _ rfl
  · rw [Word.mul]
    split
    · exact repr_light _ rfl
    · unfold Word.fallback
      rw [Word.pack_ok]
      rfl

theorem near_bounds {w : Word} (h : nearby w = true) :
    w.interval = ⟨w.lo.toInt,w.hi.toInt⟩ ∧
      Small w.lo ∧ Small w.hi ∧ w.lo.toInt ≤ w.hi.toInt := by
  simp only [nearby,Bool.and_eq_true,decide_eq_true_eq,Int64.le_iff_toInt_le] at h
  rcases h with ⟨⟨⟨a,b⟩,c⟩,d⟩
  change -281474976710656 ≤ w.lo.toInt at b
  change w.hi.toInt ≤ 281474976710656 at d
  refine ⟨Word.read_ok a,?_,?_,c⟩ <;> rw [Small,abs_le] <;> omega

theorem small_neg {a : Int64} (h : Small a) : Small (-a) := by
  rw [Small,(light_neg (small_light h)).1,abs_neg]
  exact h

theorem upper_eq {a b c d : Int64}
    (ha : Small a) (hb : Small b) (hc : Small c) (hd : Small d)
    (h : a.toInt ≤ b.toInt) (k : c.toInt ≤ d.toInt) :
    (-minimum (-b) (-a) c d).toInt =
      -((-max (max (a.toInt*c.toInt) (a.toInt*d.toInt))
        (max (b.toInt*c.toInt) (b.toInt*d.toInt))) / 2199023255552) := by
  have u := (light_neg (small_light ha)).1
  have v := (light_neg (small_light hb)).1
  have q := minimum_eq (small_neg hb) (small_neg ha) hc hd (by rw [v,u];omega) k
  rw [neg_eq _ q.2,q.1,v,u]
  have m (x y z t : ℤ) :
      min (min (-z) (-t)) (min (-x) (-y)) = -max (max x y) (max z t) := by omega
  simp only [neg_mul,m]

theorem mul_eq (x y : Word) : mul x y = x.prod y := by
  unfold mul
  split
  · rename_i h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,p,q,u⟩ := near_bounds a
    obtain ⟨f,r,s,v⟩ := near_bounds b
    let w := Word.mk (minimum x.lo x.hi y.lo y.hi) (-minimum (-x.hi) (-x.lo) y.lo y.hi) none
    have k : w.interval = (x.prod y).interval := by
      rw [Word.prod_ok,e,f]
      simp only [w,Word.interval,Word.read,(minimum_eq p q r s u v).1,upper_eq p q r s u v,
        Interval.mul,down,N18.Interpolation.LabelLaw.Ball.Chart.Fixed.up,unit]
    exact (repr_light w rfl).symm.trans ((congrArg Word.encode k).trans (repr_prod _ _))
  · rfl

end N18.Radial.Fast.ShortProduct
