import N18.Radial.ChartMidFirstPane
import N18.Radial.ChartMidArea

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

def gap : ℤ := 144115189

def inRange (A : ℤ) (G : Matrix9) : Bool :=
  decide (1441151880759 ≤ A ∧ ∀ i j, |get9 G i j| ≤ 257*unit)

def Reliable (w : Site) (L : Strip) (P : Pane) (X : Summary) (E : Edges) :=
  CellData w L P.region (matrixReal X.matrix) (real E.areaI) (real gap)
    (real X.low) (real X.high)

theorem fee_small {A G T : ℝ} {n : ℕ} (hn : n ≤ 22) (ht : 0 < T) (hA : 1/100000 ≤ A)
    (hG : |G| ≤ 257) (h : |A-T| ≤ 2*tick) :
    T*tolerance n + |T*G - A*G| ≤ A*real gap := by
  have ht₁ : tolerance n ≤ 28/100000000000 := by
    have p : (n:ℝ) ≤ 22 := by exact_mod_cast hn
    norm_num [tolerance,baseError,tick,unit]
    linarith only [p]
  have q : |T*G-A*G| ≤ 2*tick*257 := by
    rw [← sub_mul,abs_mul,abs_sub_comm]
    exact mul_le_mul h hG (abs_nonneg _) (by have := tick_pos; positivity)
  have z := mul_le_mul_of_nonneg_left ht₁ ht.le
  have g := (abs_le.mp h).1
  norm_num [tick,unit,real,gap] at g q ⊢
  linarith only [q,z,g,hA]

theorem Accurate.reliable {w : Site} {L : Strip} {P : Pane} {X : Summary} {E : Edges}
    {n : ℕ} (a : Accurate w L P X n) (hn : n ≤ 22)
    (p : P.Good) (h : E.Matches P 2) (f : E.fits 16) (r : inRange E.areaI X.matrix) :
    Reliable w L P X E := by
  obtain ⟨b,g⟩ := of_decide_eq_true r
  have u : 1/100000 ≤ real E.areaI :=
    le_trans (by norm_num [real,unit]) (real_mono b)
  refine CellData.relax a le_rfl le_rfl ((by norm_num : (0:ℝ)<1/100000).trans_le u)
    (by norm_num [real,unit,gap]) ?_
  intro i j
  refine fee_small hn p.area u ?_ (Edges.area_near p h f)
  rw [matrixReal,real,abs_div,abs_of_pos unit_cast,div_le_iff₀ unit_cast]
  exact_mod_cast g i j

namespace First

def sample : Summary := ⟨data,range.low,range.high⟩

theorem reliable : Reliable w strip pane sample edges :=
  tested.reliable (by decide) good matched small
    (show inRange edges.areaI data from by native_decide)

end First

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
