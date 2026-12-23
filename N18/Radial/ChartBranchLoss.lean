import N18.Radial.ChartBranchCaps

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


namespace Enclosure
variable {E T : Enclosure} {F G : Jet} {x : Point}


open Finset

def fine (E : Enclosure) := up (∑ i, E.upper i i) 8
def coarse (E : Enclosure) := up (∑ i, ∑ j, E.upper i j) 2

theorem sum_charge (H : Hessian) : ∑ i, charge H i = ∑ i, ∑ j, H i j := by
  unfold Box.charge
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => H j i)]
  ring

theorem fine_ok (E : Enclosure) : small E.room ≤ real E.fine := by
  let n := ∑ i, E.upper i i
  have h : (⟨n,n⟩ : Interval).Holds (real n) := ⟨le_rfl,le_rfl⟩
  have b := (h.quo (show (0:ℤ) < 8 by decide)).2
  simp only [Int.cast_ofNat,quo,n,Pay.real_sum] at b
  exact b

theorem coarse_ok (E : Enclosure) : large E.room ≤ real E.coarse := by
  let n := ∑ i, ∑ j, E.upper i j
  have h : (⟨n,n⟩ : Interval).Holds (real n) := ⟨le_rfl,le_rfl⟩
  have b := h.half.2
  simp only [half,quo,n,Pay.real_sum] at b
  rw [large,sum_charge]
  exact b

def bottom (E : Enclosure) (d δ : ℤ) :=
  let e := E.fine
  max δ (d - if δ + e ≤ d-E.limit then e else E.coarse)

theorem bottom_ok {m d δ : ℤ} {D : ℝ} (hd : real d ≤ D) (hm : m ≤ E.bottom d δ) :
    guarded D (real E.limit) (real m) (real δ) E.room := by
  have g := real_le hm
  simp only [bottom,real_max,real_sub] at g
  split at g
  · next c =>
    have a := real_le c
    rw [real_add,real_sub] at a
    exact .inl ⟨(add_le_add_right E.fine_ok _).trans (a.trans (sub_le_sub hd le_rfl)),
      g.trans (max_le_max le_rfl (sub_le_sub hd E.fine_ok))⟩
  · exact .inr (g.trans (max_le_max le_rfl (sub_le_sub hd E.coarse_ok)))

end Enclosure
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
