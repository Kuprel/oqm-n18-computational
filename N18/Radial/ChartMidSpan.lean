import N18.Radial.ChartMidNear

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


open Set

structure Span where
  low : ℤ
  high : ℤ
  deriving Repr, DecidableEq

namespace Span
def Holds (I : Span) (x : ℝ) := x ∈ Icc (real I.low) (real I.high)
def join (I J : Span) := Span.mk (min I.low J.low) (max I.high J.high)
def pad (I : Span) (k : ℤ) := Span.mk (I.low-k) (I.high+k)
def add (I J : Span) := Span.mk (I.low+J.low) (I.high+J.high)
def neg (I : Span) := Span.mk (-I.high) (-I.low)
def pt (v : ℤ) := Span.mk v v

variable {I J : Span} {x y : ℝ}

theorem point (v : ℤ) : (pt v).Holds (real v) := ⟨le_rfl,le_rfl⟩

theorem Holds.left (h : I.Holds x) (J : Span) : (I.join J).Holds x :=
  ⟨(real_mono (min_le_left _ _)).trans h.1,h.2.trans (real_mono (le_max_left _ _))⟩

theorem Holds.right (h : J.Holds x) (I : Span) : (I.join J).Holds x :=
  ⟨(real_mono (min_le_right _ _)).trans h.1,h.2.trans (real_mono (le_max_right _ _))⟩

theorem Holds.neg (h : I.Holds x) : I.neg.Holds (-x) := by
  simp only [Holds,Span.neg,real_neg,mem_Icc,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

theorem Holds.add (h : I.Holds x) (g : J.Holds y) : (I.add J).Holds (x+y) := by
  simp only [Holds,Span.add,real_add,mem_Icc]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

theorem Holds.pad (h : I.Holds x) {k : ℤ} (e : |x-y| ≤ real k) : (I.pad k).Holds y := by
  simp only [Holds,Span.pad,real_sub,real_add,mem_Icc]
  rw [abs_le] at e
  constructor <;> linarith only [e.1,e.2,h.1,h.2]

theorem near {v k : ℤ} (h : Near v x k) : ((pt v).pad k).Holds x :=
  (point v).pad (by simpa only [Near,tick,mul_one_div,real] using h)

def scan (f : ℕ → Span) (j : ℕ) : ℕ → Span
  | 0 => f j
  | n+1 => (scan f j n).join (f (j+n+1))

theorem scanned {f : ℕ → Span} {j n i : ℕ} (h₀ : j ≤ i) (h₁ : i ≤ j+n)
    (e : (f i).Holds x) : (scan f j n).Holds x := by
  induction n with
  | zero =>
    rw [scan,show j = i by omega]
    exact e
  | succ n ih =>
    rw [scan]
    by_cases p : i ≤ j+n
    · exact (ih p).left _
    · rw [show j+n+1=i by omega]
      exact e.right _

end Span

end
end N18.Radial.MidCalc
