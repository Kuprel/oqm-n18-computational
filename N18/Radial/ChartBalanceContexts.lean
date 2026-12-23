import N18.Radial.ChartBalanceSum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Bank Chart.Lattice
open N18.Interpolation.LabelLaw.Ball.Offers (Patch lowPairs)


def marginNum (s b : Bool) : ℤ := if s then (if b then 51 else 36) else 5
def margin (s b : Bool) : ℚ := (marginNum s b:ℚ) / 1070000
def floorWord (g : Box.Pair) := (Fixed.Interval.ratio (marginNum g.1 g.2) 1070000).a

theorem floorWord_ok (s b : Bool) : Fixed.real (floorWord (s,b)) ≤ (margin s b:ℝ) := by
  have h := (Fixed.Interval.ratio_ok (marginNum s b) (show (0:ℤ)<1070000 by decide)).1
  simpa only [margin,floorWord,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Int.cast_ofNat] using h

def context (p q : Ball.Data) (d : ℚ) (ps : List Patch) (s b : Bool) (i : Fin 22) :
    Context :=
  ⟨p,q,s,b,d,(catalogue i).m,(catalogue (i+1)).m,segment lowPairs i (i+1),
    segment ps i (i+1),margin s b⟩

def Covers (p q : Ball.Data) (d : ℚ) (ps : List Patch) :=
  ∀ s b i, (context p q d ps s b (startId s b i)).Passed

theorem projected (D : Zone) (e : D.Good) {y : Box.Point} (hy : y ∈ cube Box.Pair)
    {d : ℝ} (hd : d ≠ 0) (a : Bool) :
    Project (d*(D.c.val y/d)) (D.α.sin.val y) (D.offset a y) ((D.X a).val y) ((D.U a).val y) := by
  rw [mul_div_cancel₀ _ hd]
  exact project D a e hy

theorem sin_range (D : Zone) {y : Box.Point} (hy : y ∈ cube Box.Pair) :
    D.α.sin.val y ∈ Icc (0:ℝ) 1 := by
  have h := Fixed.Series.Anchor.latitude (D:=D) hy
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith only [h.2,pi_pos]),Real.sin_le_one _⟩

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
