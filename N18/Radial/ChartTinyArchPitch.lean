import N18.Radial.ChartTinyArchDual

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Cap (shape mid twin swap)

def pitch (z : ℝ) (v : Row ℚ) :=
  (1-z)^2*(v.get 0:ℝ) + 2*z*(1-z)*(v.get 1:ℝ) + z^2*(v.get 2:ℝ)

theorem pitch_line (a b : ℚ) (v : Row ℚ) (t : ℝ) :
    pitch (line a b t) v =
      line (line (atPair a a v) (atPair a b v) t)
        (line (atPair a b v) (atPair b b v) t) t := by
  unfold pitch atPair line
  push_cast
  ring

theorem pitch_upper (q : Weights) (v : Row ℚ) {z : ℝ} (hz : z ∈ Icc (q.low:ℝ) q.high) :
    pitch z v ≤ q.price v := by
  have a : (atPair q.low q.low v:ℝ) ≤ q.price v := Rat.cast_le.mpr (le_max_left (atPair q.low q.low v)
    (max (atPair q.low q.high v) (atPair q.high q.high v)))
  have b : (atPair q.low q.high v:ℝ) ≤ q.price v := Rat.cast_le.mpr ((le_max_left (atPair q.low q.high v)
    (atPair q.high q.high v)).trans (le_max_right (atPair q.low q.low v) _))
  have c : (atPair q.high q.high v:ℝ) ≤ q.price v := Rat.cast_le.mpr ((le_max_right (atPair q.low q.high v)
    (atPair q.high q.high v)).trans (le_max_right (atPair q.low q.low v) _))
  suffices h : ∃ t ∈ Icc (0:ℝ) 1, z = line q.low q.high t by
    obtain ⟨t,ht,rfl⟩ := h
    rw [pitch_line]
    exact line_bound ht (line_bound ht a b) (line_bound ht b c)
  rcases hz.1.eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [line,h]⟩
  have hs := sub_pos.mpr (h.trans_le hz.2)
  refine ⟨(z-q.low)/((q.high:ℝ)-q.low),
    ⟨div_nonneg (sub_nonneg.mpr hz.1) hs.le,(div_le_one hs).mpr (sub_le_sub_right hz.2 _)⟩,?_⟩
  unfold line
  field_simp
  ring

def nodePrice (e : Envelope) (p : Values) (k : KeyId) := e.weights.price (p.get k)

theorem on_node (k : KeyId) (p : Values) (s b : Bool) {R : Frame} (hR : Interior R) :
    (∑ j : Slot, mid (k,j) (tag s b R) * vector p (k,j)) =
    Bank.hat k s b (Hats.height R) * pitch (Phase.x R^2) (p.get k) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ,Cap.mid_eq _ _ _ hR,vector,TinyNative.Delta.entry,pitch,shape]
  ring

theorem bill_eq (p : Values) (s b : Bool) {R : Frame} (hR : Interior R) :
    bill mark (vector p) (tag s b R) =
      ∑ k, Bank.hat k s b (Hats.height R) * pitch (Phase.x R^2) (p.get k) := by
  have h := Cap.sum_twin (symm p) (fun i => mark i (tag s b R))
  change (∑ i, vector p i * mid i (tag s b R)) = _ at h
  simp only [mul_comm (vector p _)] at h
  rw [bill,← h,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => on_node i p s b hR

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
