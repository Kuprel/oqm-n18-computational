import N18.Radial.ChartMidCosine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


def reduce (X : Slices) (j : Fin 22) (h : Fin 4) :=
  ∑ a : Slot, Bank.components X (j,a) * projection a h

def compressed (X : Slices) : V 88 :=
  fun i => reduce X (index88.symm i).1 (index88.symm i).2

def kernel (r : ℝ) (ps : List Patch) : Rect 88 88 :=
  fun i j =>
    let a := index88.symm i
    let b := index88.symm j
    if a.2 = b.2 then block r ps a.1 b.1 a.2 else 0

theorem by_block (r : ℝ) (ps : List Patch) (i j : Fin 22) (X Y : Slices) :
    (∑ a : Slot, ∑ b : Slot,
      Bank.components X (i,a) * (Bank.both r ps (i,a) (j,b) * Bank.components Y (j,b))) =
    ∑ h, reduce X i h * (block r ps i j h * reduce Y j h) := by
  simp only [expand_both,reduce,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun h _ => sum_congr rfl fun a _ => by ring

theorem compressed_cross (r : ℝ) (ps : List Patch) (X Y : Slices) :
    cross (kernel r ps) (compressed X) (compressed Y) =
      applyRates (Bank.both r ps) (Bank.components X) (Bank.components Y) := by
  have ax (f : Axis → ℝ) : (∑ i, f i) = ∑ i : Fin 22, ∑ a : Slot, f (i,a) :=
    Fintype.sum_prod_type _
  simp only [cross,act,Shells.inner,applyRates,expand88,ax,compressed,kernel,
    Equiv.symm_apply_apply,ite_mul,zero_mul,sum_ite_eq,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => (by_block r ps i j X Y).symm

theorem energy (r : ℝ) {ps : List Patch} (hp : ps.all matchPair = true) (X Y : Slices) :
    cross (kernel r ps) (compressed X) (compressed Y) =
      jointCross r ps X Y + jointCross r ps Y X := by
  rw [compressed_cross]
  exact both_eq r hp id X Y

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
