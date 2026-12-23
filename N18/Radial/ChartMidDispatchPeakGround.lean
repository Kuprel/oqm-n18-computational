import N18.Radial.ChartMidDispatchPeakBand

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Peak
open Chart.Latitude Chart.Latitude.Cover Mesh Tiny North Fixed Fixed.Interval Fixed.Series


def clip (n : ℤ) := min (Fixed.unit*247/250) (max 0 n)

theorem clip_range (n : ℤ) : real (clip n) ∈ Icc (0:ℝ) (247/250) := by
  have lo : 0 ≤ clip n :=
    le_min (by decide) (le_max_left _ _)
  have hi : clip n ≤ Fixed.unit*247/250 := min_le_left _ _
  exact ⟨real_zero.ge.trans (real_le lo),
    (real_le hi).trans (by norm_num [real,Fixed.unit])⟩

def coefficientAt (n : ℤ) (l : ℕ) :=
  let q := clip n + clip n
  (⟨q,q⟩ : Interval).mul (Pay.ratio l)

def table (r : Fast.Cache 13 ℤ) (l : ℕ) :=
  Fast.cache fun i => Fast.Word.encode (coefficientAt (r.get i) l)

def weight (r : Fast.Cache 13 ℤ) (l : ℕ) (i : Fin 13) :=
  (2*real (clip (r.get i)))*rad l

theorem weight_ok (r : Fast.Cache 13 ℤ) (l : ℕ) (i : Fin 13) :
    ((table r l).get i).interval.Holds (weight r l i) := by
  simp only [table,Fast.cache_ok,Fast.Word.encode_ok,coefficientAt,weight]
  apply Interval.Holds.mul _ (Pay.ratio_ok _)
  simp [Holds,real_add,two_mul]

theorem weight_nn (r : Fast.Cache 13 ℤ) (l : ℕ) (i : Fin 13) :
    0 ≤ weight r l i :=
  mul_nonneg (mul_nonneg (by norm_num) (clip_range _).1) (by unfold rad; positivity)


def innerRate (B : Chart.Latitude.Band) (P Q : Slopes) :=
  min (eval B false P Q).a (eval B true P Q).a

def innerSlopes (C T : Pair) (polar : Bool) : Fast.Cache 13 ℤ :=
  let P := Slopes.pack .axis (base polar)
  let Q := Slopes.pack .axis Records.high
  Fast.cache fun i => innerRate (strip C T i) P Q

variable {L : Lattice.Layout} {C T : Pair} {polar : Bool}
    {p t : ℝ} {l : ℕ}

theorem rate_le (C T : Pair) (i : Fin 13) {t : ℝ}
    (phase : polar = true ↔ 99/100 ≤ t)
    (hp : 0 ≤ (innerSlopes C T polar).get i) (a : Bool) :
    real (clip ((innerSlopes C T polar).get i)) ≤
      real ((eval (strip C T i) a (Slopes.pack .axis (Source.first t).data)
        (Slopes.pack .axis Source.inner.data)).a) := by
  apply real_le
  unfold clip
  rw [max_eq_right hp]
  apply (min_le_right _ _).trans
  simp only [innerSlopes,Fast.cache_ok,base_eq phase,innerRate]
  cases a
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem ground (hp : p ∈ Icc (201/400:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1)
    (phase : polar = true ↔ 99/100 ≤ t)
    (hc : bias p ∈ Icc (rad C.1) (rad C.2)) (hy : t ∈ Icc (rad T.1) (rad T.2))
    (hl : rad l ≤ bias p) :
    Ground L (weight (innerSlopes C T polar) l) (surface high (3/50) (bias p) t) := by
  intro v R h hr
  split
  · next e =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    rw [a,b]
    let i := v.2.1.1
    have f : (strip C T i).Fits (state hp ht) R :=
      ⟨width_ok hc,width_ok hy,heights_ok (v:=v) h⟩
    let n := (innerSlopes C T polar).get i
    change 2*real (clip n)*rad l*Hats.height R ≤ _
    rcases le_total 0 n with hn|hn
    · refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) (clip_range n).1))
        hr.height.1.le).trans (floor_improved hp ht hr (clip_range n) ?_)
      exact fun j => strong j f hr (rate_le C T i phase hn j)
    · have z : clip n = 0 := by rw [clip,max_eq_left hn]; decide
      rw [z,real_zero,mul_zero,zero_mul,zero_mul]
      exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)

end Chart.First.Inland.Peak
end
end N18.Interpolation.LabelLaw.Ball
