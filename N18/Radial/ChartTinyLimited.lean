import N18.Radial.ChartTinyMounted

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


open Ledger

def ordered : ℝ → List Row → Prop
  | _,[] => True
  | p,t::ts => t.Ordered p ∧ ordered (t.price t.L) ts

theorem ordered.none {ts : List Row} {a p : ℝ} (h : ordered p ts) (ha : a ≤ p) :
    Ledger.value ts a = 0 := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    have f := ha.trans h.1.start
    have g := f.trans (le_add_of_nonneg_right (mul_nonneg h.1.slope h.1.width))
    simp only [Ledger.value,List.map_cons,List.sum_cons,t.none a f h.1.slope h.1.width,zero_add]
    exact ih h.2 g

/-- A monotone schedule needs checks only until its mass reaches the
budget. The marginal price at that point is enough for all larger
test prices. -/
def licensed (c r : ℝ) : ℝ → ℝ → ℝ → List Row → Prop
  | _,m,b,[] => m^2 ≤ r*b
  | p,m,b,t::ts =>
    t.Ordered p ∧ m^2 ≤ r*b ∧
      ((c ≤ m ∧ ordered (t.price t.L) ts) ∨
       (m*(m+t.mass t.L) ≤ r*(b+t.P*t.mass t.L) ∧
        licensed c r (t.price t.L) (m+t.mass t.L) (b+t.fee t.L) ts))

namespace licensed
variable {c r p m b : ℝ} {ts : List Row} (h : licensed c r p m b ts)
include h

theorem start : m^2 ≤ r*b := by
  cases ts with
  | nil => exact h
  | cons t l => exact h.2.1

theorem sorted : ordered p ts := by
  induction ts generalizing p m b with
  | nil => trivial
  | cons t ts ih =>
    refine ⟨h.1,?_⟩
    rcases h.2.2 with e|e
    · exact e.2
    exact ih e.2

theorem support (hr : 0 < r) (a : ℝ) :
    ∃ x ∈ Icc (min p a) a, 2*x*m-b + Ledger.value ts x + 2*(a-x)*c ≤ r*a^2 := by
  have valid {x y : ℝ} (q : x^2 ≤ r*y) : 2*a*x-y ≤ r*a^2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [sq_nonneg (x-r*a),q]
  induction ts generalizing p m b with
  | nil =>
    exact ⟨a,⟨min_le_right _ _,le_rfl⟩,by simpa [Ledger.value] using valid h.start⟩
  | cons t ts ih =>
    have s := h.sorted
    obtain ⟨h₀,h₁,h'⟩ := h
    rcases h' with ⟨hc,_⟩|⟨h₂,h₃⟩
    · refine ⟨min p a,⟨le_rfl,min_le_right _ _⟩,?_⟩
      rw [s.none (min_le_left _ _)]
      linarith only [valid h₁,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (min_le_right p a))]
    rcases le_or_gt (t.price t.L) a with he|he
    · obtain ⟨x,hx,hv⟩ := ih h₃
      have f := (min_eq_left he).ge.trans hx.1
      have g : p ≤ t.price t.L :=
        h₀.start.trans (le_add_of_nonneg_right (mul_nonneg h₀.slope h₀.width))
      refine ⟨x,⟨(min_le_left _ _).trans (g.trans f),hx.2⟩,?_⟩
      rw [show Ledger.value (t::ts) x = t.excess x + Ledger.value ts x by simp [Ledger.value],
        t.full x f h₀.slope h₀.width]
      linarith only [hv]
    obtain ⟨n,hn,e⟩ := t.part a he h₀.slope h₀.width
    refine ⟨a,⟨min_le_right _ _,le_rfl⟩,?_⟩
    rw [show Ledger.value (t::ts) a = t.excess a + Ledger.value ts a by simp [Ledger.value],
      h₃.sorted.none he.le,e]
    linarith only [valid (t.valid h₁ h₂ h₃.start hn)]

end licensed

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
