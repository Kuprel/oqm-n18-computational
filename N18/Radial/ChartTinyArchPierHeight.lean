import N18.Radial.ChartTinyDeltaPier
import N18.Radial.ChartTinyArchPortRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Berth
open Finset

def coins (D : TinyNative.Key → TinyNative.Node) (e : Envelope) (p : Values) :=
  e.caps.map fun u =>
    Pier.Coin.mk u.2 (D u.1).m (e.weights.price (p.get u.1))

theorem height_sum (R : Frame) :
    ∑ i, Bank.hat i true true (Hats.height R) * ((Native.table i).m : ℝ) =
    Hats.height R := by
  refine Eq.trans ?_ (tent_height R)
  symm
  refine Fintype.sum_of_injective toKey
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin 22 => i.val) h)) _ _ ?_ ?_
  · intro j hj
    have h : ¬ j.val < 9 := fun g => hj ⟨⟨j.val,g⟩,rfl⟩
    have k : ∀ k : Fin 22, ¬ k.val < 9 →
        (true,true) ≠ ((catalogue k).straight,(catalogue k).positive) := by decide +kernel
    rw [Bank.hat,if_neg (k j h),zero_mul]
  intro i
  simp only [Bank.hat,(toKey_north _).1,(toKey_north _).2,if_true]
  rfl

theorem shift_upper {e : Envelope} {R : Frame} (h : Encloses e true true R)
    (hR : Interior R) (p : Values) (s : ℚ) :
    bill mark (vector p) (northTag R) - (s:ℝ) * Hats.height R ≤
      (Envelope.bound ((coins Native.table e p).map fun u => (u.cap,u.quote-s*u.height)):ℝ) := by
  obtain ⟨hz,v,he,hv⟩ := h
  let f (i : KeyId) := nodePrice e p i - s*(Native.table i).m
  change bill mark (vector p) (tag true true R) - _ ≤ _
  rw [bill_eq p true true hR]
  conv_lhs =>
    rhs
    rw [← height_sum R,mul_sum]
  rw [← sum_sub_distrib]
  have ht := value f v (hat_nn true true R) hv (hat_one true true hR)
  simp only [coins,he,TinyNative.Delta.collect,List.map_map,Function.comp_def,segment,f,nodePrice] at ht ⊢
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ht
  rw [Rat.cast_sub,Rat.cast_mul,mul_sub,mul_left_comm _ (s:ℝ)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (pitch_upper _ (p.get i) hz)
    (hat_nn true true R i)) le_rfl

end Berth
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
