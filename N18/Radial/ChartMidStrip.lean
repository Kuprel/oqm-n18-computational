import N18.Radial.ChartMidBranch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real Chart.Lattice

structure Strip where
  straight : Bool
  positive : Bool
  band : Fin 13

namespace Strip
variable (L : Strip)

def left := startId L.straight L.positive L.band
def right := nextId L.straight L.positive L.band
def lo := Lattice.low L.straight L.positive L.band
def hi := Lattice.high L.straight L.positive L.band
def z := frac L.straight L.positive L.band

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem gaps : ∀ s b i, 0 ≤ (catalogue (startId s b i)).m ∧
    (catalogue (nextId s b i)).m ≤ 1 ∧
    (1:ℚ)/25 ≤ (catalogue (nextId s b i)).m - (catalogue (startId s b i)).m := by
  decide +kernel

theorem width : 0 ≤ L.lo ∧ L.hi ≤ 1 ∧ 1/25 ≤ L.hi-L.lo := by
  unfold hi lo Lattice.low Lattice.high
  obtain ⟨h,u,g⟩ := gaps L.straight L.positive L.band
  exact ⟨by exact_mod_cast h,by exact_mod_cast u,by simpa using Rat.cast_le (K:=ℝ) |>.mpr g⟩

def shape (i : Fin 2) (x : ℝ) := if i=0 then 1-L.z (sin x) else L.z (sin x)

theorem shape_bound (i : Fin 2) (x : ℝ) : |L.shape i x| ≤ 50 := by
  have ⟨p,q,r⟩ := L.width
  have d : 0 < L.hi-L.lo := by linarith
  have t : |L.z (sin x)| ≤ 50 := by
    change |(sin x-L.lo)/(L.hi-L.lo)| ≤ 50
    rw [abs_div,abs_of_pos d,div_le_iff₀ d,abs_le]
    constructor <;> linarith only [p,q,r,neg_one_le_sin x,sin_le_one x]
  unfold shape
  split
  · change |1-(sin x-L.lo)/(L.hi-L.lo)| ≤ 50
    nth_rw 1 [← div_self d.ne']
    rw [← sub_div,abs_div,abs_of_pos d,
      div_le_iff₀ d,abs_le]
    constructor <;> linarith only [p,q,r,neg_one_le_sin x,sin_le_one x]
  · exact t

theorem shape_spec (i : Fin 2) : BiSpec 1 (fun x _ => L.shape i x) := by
  have h : BiSpec 1 (fun x _ => L.z (sin x)) := by
    have e := (BiSpec.sin_x.sum (BiSpec.const (-L.lo))).times ((L.hi-L.lo)⁻¹)
    simpa only [z,frac,lo,hi,sub_eq_add_neg,div_eq_inv_mul] using e
  by_cases p : i = 0
  · simp only [shape,p,if_true,sub_eq_add_neg]
    exact (BiSpec.const _).sum (by simpa only [neg_one_mul] using h.times (-1))
  · simpa only [shape,if_neg p] using h

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
