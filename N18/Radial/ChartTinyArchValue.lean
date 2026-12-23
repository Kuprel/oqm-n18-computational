import N18.Radial.ChartTinyArchCaps

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


/-- Shift by the least price of the participating heights. The
intercept is paid once by the partition of unity. -/
theorem value {h : KeyId → ℝ} (p v : Vector)
    (hn : ∀ i, 0 ≤ h i) (hv : ∀ i, h i ≤ v i) (he : (∑ i, h i) = 1) :
    ∑ i, h i * (p i:ℝ) ≤
      (Envelope.bound ((segment v).map fun i => (v i,p i)) : ℝ) := by
  let D := (segment v).map fun i => (v i,p i)
  let a := D.foldl (fun x y => min x y.2) 100
  let b := D.foldl (fun x y => max x y.2) 0
  have part (i : KeyId) (e : 0 < v i) : (v i,p i) ∈ D :=
    List.mem_map.mpr ⟨i,(segment_mem v i).mpr e,rfl⟩
  have zero (i : KeyId) (e : ¬ 0 < v i) : h i = 0 :=
    le_antisymm ((hv i).trans (by exact_mod_cast not_lt.mp e)) (hn i)
  change _ ≤ ((min b (a+(D.map fun z => z.1*(z.2-a)).sum):ℚ):ℝ)
  rw [Rat.cast_min]
  refine le_min ?_ ?_
  · have g (i : KeyId) : h i * (p i:ℝ) ≤ h i * (b:ℝ) := by
      by_cases e : 0 < v i
      · exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (max_price _ _ (part i e))) (hn i)
      simp [zero i e]
    exact le_trans (Finset.sum_le_sum (fun i _ => g i)) (by rw [← Finset.sum_mul,he,one_mul])
  have m : (D.map fun z => z.1*(z.2-a)).sum =
      ∑ i, if 0 < v i then v i*(p i-a) else 0 := by
    rw [← sum_segment v p a]
    simp only [D,List.map_map,Function.comp_def]
  rw [m,Rat.cast_add,Rat.cast_sum]
  have f : (a:ℝ) = ∑ i, h i * (a:ℝ) := by rw [← Finset.sum_mul,he,one_mul]
  rw [f,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · next e =>
    have q : (a:ℝ) ≤ p i := Rat.cast_le.mpr (min_price _ _ (part i e))
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (hv i) (sub_nonneg.mpr q)]
  next e => simp [zero i e]


theorem hat_nn (s b : Bool) (R : Frame) (i : KeyId) :
    0 ≤ Bank.hat i s b (Hats.height R) := by
  simp only [Bank.hat]
  split
  · exact (Hats.hat_range (Lattice.hats i) _).1
  exact le_rfl

theorem hat_one (s b : Bool) {R : Frame} (hR : Interior R) :
    (∑ i, Bank.hat i s b (Hats.height R)) = 1 := by
  obtain ⟨i,hi⟩ := Mid.spans (x := Hats.height R) ⟨hR.height.1,hR.height.2.le⟩
  have h := Lattice.hat_sum s b i hi (fun _ => 1)
  simp only [one_mul,blend,mul_one,sub_add_cancel] at h
  exact h

def Encloses (e : Envelope) (s b : Bool) (R : Frame) :=
  Phase.x R^2 ∈ Icc (e.weights.low:ℝ) e.weights.high ∧
    ∃ v : Vector, e.caps = TinyNative.Delta.collect v ∧ ∀ i, Bank.hat i s b (Hats.height R) ≤ v i

theorem Encloses.upper {e : Envelope} {s b : Bool} {R : Frame}
    (h : Encloses e s b R) (hR : Interior R) (p : Values) :
    bill mark (vector p) (tag s b R) ≤ (e.upper p:ℝ) := by
  obtain ⟨hz,v,he,hv⟩ := h
  let f (i : KeyId) := nodePrice e p i
  rw [bill_eq p s b hR]
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pitch_upper _ (p.get i) hz) (hat_nn s b R i)) ?_
  have ht := value f v (hat_nn s b R) hv (hat_one s b hR)
  simp only [Envelope.upper,he,TinyNative.Delta.collect,List.map_map,Function.comp_def,
    segment,f,nodePrice] at ht ⊢
  exact ht

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
