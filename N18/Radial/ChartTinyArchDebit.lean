import N18.Radial.ChartTinyArchCrest

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta



open TinyNative.Delta (radial)

def Grounded (p : Values) :=
  ∀ i : Fin 9, level i = 0 → ∀ j : Slot, TinyNative.Delta.entry p (toKey i,j) = 0

theorem le_fold {x : ℚ} {l : List ℚ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact le_max_left _ _
    exact (ih e).trans (le_max_right _ _)

namespace Encloses
variable {e : Envelope} {R : Frame} (h : Encloses e true true R) (hR : Interior R)
    {p : Values} (hp : Grounded p)
include h hR hp

theorem radial_price :
    bill mark (vector p) (northTag R) ≤ (radial Native.table e p:ℝ) * Hats.height R := by
  refine primary_rate ?_
  intro i hi
  rcases levels i with hz|hz
  · have zero (j : Slot) : vector p (toKey i,j) = 0 := by
      rw [vector,hp i hz,Rat.cast_zero]
    simp [tone,zero,hz]
  obtain ⟨u,v,hv,hf⟩ := h
  have hv' : 0 < v (toKey i) := by
    have g : tent i R ≤ v (toKey i) := by
      simpa only [Bank.hat,(toKey_north _).1,(toKey_north _).2,if_true,
        tent,Node.weight,Hats.height,Key.node] using hf (toKey i)
    exact_mod_cast hi.trans_le g
  have hm : (toKey i,v (toKey i)) ∈ e.caps := by
    rw [hv]
    exact List.mem_map.mpr ⟨toKey i,(segment_mem v _).mpr hv',rfl⟩
  have hq : e.weights.price (p.get (toKey i)) / level i ≤ radial Native.table e p := by
    refine le_fold (List.mem_map.mpr ⟨_,hm,?_⟩)
    dsimp only
    rw [if_pos (show 0 < (Native.table (toKey i)).m from hz)]
    rfl
  rw [tone_eq p i hR]
  exact (pitch_upper _ _ u).trans (Rat.cast_le.mpr ((div_le_iff₀ hz).mp hq) |>.trans_eq
    (Rat.cast_mul _ _))

theorem debit_price {l : ℚ} (hl : (l:ℝ) ≤ Hats.height R) :
    bill mark (vector p) (northTag R) ≤ (TinyNative.Delta.debit Native.table e p l:ℝ) *
      Hats.height R := by
  have hr := h.radial_price hR hp
  unfold TinyNative.Delta.debit
  split
  · next f =>
    rw [Rat.cast_min,min_mul_of_nonneg _ _ (show 0 ≤ Hats.height R from abs_nonneg _)]
    refine le_min hr ((h.upper hR p).trans ?_)
    have z : (0:ℝ) < l := by exact_mod_cast f
    rw [Rat.cast_max,Rat.cast_zero,Rat.cast_div]
    exact ((div_le_iff₀ z).mp (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hl (le_max_left ..))
  exact hr

end Encloses

theorem debit_nn (e : Envelope) (p : Values) (l : ℚ) :
    0 ≤ TinyNative.Delta.debit Native.table e p l := by
  have h : 0 ≤ radial Native.table e p := by
    unfold TinyNative.Delta.radial
    generalize List.map _ _ = xs
    induction xs with
    | nil => exact le_rfl
    | cons _ _ ih => exact ih.trans (le_max_right ..)
  unfold TinyNative.Delta.debit
  split
  · exact le_min h (le_max_left ..)
  exact h

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
