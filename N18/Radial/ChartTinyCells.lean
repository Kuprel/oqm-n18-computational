import N18.Radial.ChartTinyPlan
import N18.Radial.ChartWords

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

abbrev Cells := Axis → Axis → ℚ

def applyCell (c : Coeff) (i j : Slot) : ℚ :=
  let x := i.2.val
  let y := j.2.val
  (if i.1 = j.1 then c.same else c.diff) +
    c.linear * ((x:ℚ)+y-(x:ℚ)*y) +
    c.square * ((if x+2 = y ∨ y+2 = x then 4 else 0) + (if x*y = 1 then 6 else 0))

theorem applyCell_eq (c : Coeff) (i j : Slot) :
    (applyCell c i j:ℝ) = c.eval i j := by
  unfold applyCell Coeff.eval linearSlot squareSlot
  dsimp only
  split_ifs <;> push_cast <;> rfl

def cacheAxis {α : Type} (f : Axis → α) : Axis → α :=
  let table (b : Bool) := cache (fun i => cache fun j => f (i,b,j))
  let s := table false
  let t := table true
  fun i => if i.2.1 then t i.1 i.2.2 else s i.1 i.2.2

theorem cacheAxis_eq {α : Type} (f : Axis → α) : cacheAxis f = f := by
  funext ⟨i,b,j⟩
  cases b <;> simp [cacheAxis,cache_eq]

def kernel (b : Bool) (ps : List Patch) : Cells :=
  let P := cache (fun i => cache (fun j => packed b ps i j))
  cacheAxis fun i => cacheAxis fun j => applyCell (P i.1 j.1) i.2 j.2

def Fits (U : Cells) (K : Rates) := ∀ i j, (U i j:ℝ) = K i j

theorem base_ok (ps : List Patch) : Fits (kernel true lowPairs) (Bank.both 0 ps) := by
  intro i j
  simp [kernel,cache_eq,cacheAxis_eq,applyCell_eq,Bank.both_packed,blend]

theorem top_ok (ps : List Patch) : Fits (kernel false ps) (Bank.both 1 ps) := by
  intro i j
  simp [kernel,cache_eq,cacheAxis_eq,applyCell_eq,Bank.both_packed,blend]

def weight (i : Slot) : ℚ := if i.2 = 1 then 1/8 else 3/16

theorem weight_eq (i : Slot) : (weight i:ℝ) = mean i := by
  unfold weight mean
  split <;> norm_num

def largest {I : Type} [Fintype I] [Nonempty I] (f : I → ℚ) :=
  Finset.univ.sup' Finset.univ_nonempty f

theorem le_largest {I : Type} [Fintype I] [Nonempty I] (f : I → ℚ) (i : I) :
    f i ≤ largest f := Finset.le_sup' f (Finset.mem_univ i)

def rate (U : Cells) (p : Vector) (i : Axis) : ℚ :=
  ∑ j : Axis, U i j * (weight j.2 * p j.1)

def prices (U : Cells) (p : Vector) : Vector :=
  cache fun k => largest (fun s : Slot => rate U p (k,s))

variable {U : Cells} {K : Rates} (h : Fits U K)
include h

theorem rate_eq (p : Vector) (i : Axis) :
    (rate U p i:ℝ) = quote K (spread p) i := by
  unfold Fits at h
  simp [rate,quote,h,spread,weight_eq]

theorem row (p : Vector) (i : Axis) :
    quote K (spread p) i ≤ flat (prices U p) i := by
  rw [← rate_eq h,flat,prices,cache_eq]
  exact_mod_cast le_largest (fun s : Slot => rate U p (i.1,s)) i.2

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
