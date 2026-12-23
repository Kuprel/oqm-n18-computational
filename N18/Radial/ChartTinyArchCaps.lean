import N18.Radial.ChartTinyArchPitch
import N18.Radial.ChartTinyDeltaEnvelope

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def segment (v : Vector) :=
  (List.finRange 22).filter (fun i => decide (0 < v i))

theorem segment_mem (v : Vector) (i : KeyId) : i ∈ segment v ↔ 0 < v i := by
  simp [segment,List.mem_finRange]

theorem collected {v : Vector} (hv : ∀ i, 0 ≤ v i) (i : KeyId) :
    Envelope.height (TinyNative.Delta.collect v) i = v i := by
  have e (ks : List KeyId) : Envelope.height (ks.map fun j => (j,v j)) i =
      if i ∈ ks then v i else 0 := by
    induction ks with
    | nil => simp [Envelope.height]
    | cons j ks ih =>
      by_cases h : i = j
      · simp [h,Envelope.height]
      simp [Envelope.height,Ne.symm h,ih,h]
  change Envelope.height ((segment v).map fun j => (j,v j)) i = v i
  rw [e]
  simp only [segment_mem]
  split
  · rfl
  exact ((hv i).antisymm (not_lt.mp (by assumption)))

theorem sum_segment (v p : Vector) (c : ℚ) :
    ((segment v).map fun i => v i * (p i-c)).sum =
      ∑ i, if 0 < v i then v i * (p i-c) else 0 := by
  rw [← Native.total_eq]
  have e (ks : List KeyId) :
      ((ks.filter fun i => decide (0 < v i)).map fun i => v i * (p i-c)).sum =
        (ks.map fun i => if 0 < v i then v i*(p i-c) else 0).sum := by
    induction ks with
    | nil => rfl
    | cons i ks ih =>
      by_cases h : 0 < v i <;> simp [h,ih]
  exact e _

theorem min_price {D : List (ℚ × ℚ)} (a : ℚ) (u : ℚ × ℚ) (hu : u ∈ D) :
    D.foldl (fun x y => min x y.2) a ≤ u.2 := by
  have mono (e : ℚ) (L : List (ℚ × ℚ)) :
      L.foldl (fun x y => min x y.2) e ≤ e := by
    induction L generalizing e with
    | nil => exact le_rfl
    | cons q L ih => exact (ih (min e q.2)).trans (min_le_left _ _)
  induction D generalizing a with
  | nil => contradiction
  | cons q D ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · exact (mono (min a u.2) D).trans (min_le_right _ _)
    exact ih _ h

theorem max_price {D : List (ℚ × ℚ)} (a : ℚ) (u : ℚ × ℚ) (hu : u ∈ D) :
    u.2 ≤ D.foldl (fun x y => max x y.2) a := by
  have mono (e : ℚ) (L : List (ℚ × ℚ)) :
      e ≤ L.foldl (fun x y => max x y.2) e := by
    induction L generalizing e with
    | nil => exact le_rfl
    | cons q L ih => exact (le_max_left _ _).trans (ih (max e q.2))
  induction D generalizing a with
  | nil => contradiction
  | cons q D ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · exact (le_max_right _ _).trans (mono _ _)
    exact ih _ h

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
