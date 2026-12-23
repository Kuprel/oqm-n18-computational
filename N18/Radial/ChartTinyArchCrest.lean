import N18.Radial.ChartTinyArchValue
import N18.Radial.ChartTinyCrest

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta




theorem roof {s b : Bool} {l u : ℚ} {R : Frame} (hz : Hats.height R ∈ Icc (l:ℝ) u)
    (i : KeyId) : Bank.hat i s b (Hats.height R) ≤ TinyNative.Delta.crest Native.table s b l u i := by
  rw [TinyNative.Delta.crest]
  split
  · exact Cap.crest_ok s b hz i
  next e =>
    dsimp only [Native.table,Native.node] at e
    rw [Rat.cast_zero]
    simp only [Bank.hat]
    split
    · next f =>
      have k := Lattice.hats i
      refine (Hats.hat_zero k ?_).le
      rcases not_and_or.mp ((not_and.mp e) f) with h|h
      · have a := hz.2.trans_lt (Rat.cast_lt.mpr (lt_of_not_ge h))
        refine Or.inl ⟨a.le,k.mid.lt_of_ne ?_⟩
        intro z
        rw [k.leftEnd z] at a
        exact (abs_nonneg _).not_gt a
      · have a := (Rat.cast_lt.mpr (lt_of_not_ge h)).trans_le hz.1
        refine Or.inr ⟨a.le,k.mid'.lt_of_ne ?_⟩
        intro z
        rw [← z,k.rightEnd z] at a
        exact (zed_bound R).not_gt a
    exact le_rfl

theorem encloses {s b : Bool} {l u : ℚ} {R : Frame} (hz : Hats.height R ∈ Icc (l:ℝ) u)
    (q : Weights) (h : Phase.x R ^ 2 ∈ Icc (q.low:ℝ) q.high) (m : Row ℚ) :
    Encloses (make (TinyNative.Delta.crest Native.table s b l u) q m) s b R :=
  ⟨h,_,rfl,roof hz⟩

theorem tone_eq (p : Values) (i : Fin 9) {R : Frame} (hR : Interior R) :
    tone (vector p) R i = pitch (Phase.x R^2) (p.get (toKey i)) := by
  rw [tone,Fintype.sum_prod_type,← longitude_eq]
  simp [Fin.sum_univ_succ,hR.regular,Mesh.factor,vector,TinyNative.Delta.entry,pitch]
  ring

theorem levels (i : Fin 9) : level i = 0 ∨ 0 < level i := by
  fin_cases i <;> norm_num [level,toKey,catalogue]

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
