import N18.Radial.ChartMidTwin
import N18.Radial.ChartMidGlide

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Twin
open Limb (Prepared)

variable {n : ℕ} (w : Cache n ℤ) (g : Grid n SamplePoint) (r p : Role)

theorem rim_eq (i : Fin 9) :
    (rim w g p).get i = get9 (Direct.matrix w g p) i 0 := by
  simp only [rim,get9,Direct.matrix,cache_ok,Fin.val_zero,Nat.zero_le,if_true]

theorem transpose (i : Fin 9) :
    get9 (Direct.matrix w g p) i 0 = get9 (Direct.matrix w g p) 0 i := by
  by_cases h : i.val = 0
  · rw [show i = 0 from Fin.ext h]
  · have u : ¬i.val ≤ 0 := by omega
    simp only [get9,Direct.matrix,cache_ok,Fin.val_zero,Nat.zero_le,if_true,u,if_false]

theorem agree (hs : r.range.scale = p.range.scale) (ho : r.range.offset = p.range.offset)
    (i : Fin 9) (hi : i.val ≠ 0) (x : SamplePoint) :
    (r.entry x).get i = (p.entry x).get i := by
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i ≠ 0 from fun h => hi (by rw [h];rfl))
  simp only [Role.entry,Specimen.get,Fin.cases_succ,Interval.fraction,hs,ho]

theorem shared (hs : r.range.scale = p.range.scale) (ho : r.range.offset = p.range.offset)
    (i j : Fin 9) (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    get9 (Direct.matrix w g r) i j = get9 (Direct.matrix w g p) i j := by
  simp only [Direct.matrix_eq,Limb.matrix_eq,get9,matrix9,cache_ok,Role.pack,
    cell_eq,gramEntry,Specimen.save,agree r p hs ho i hi,agree r p hs ho j hj]

theorem pieces_eq (hs : r.range.scale = p.range.scale) (ho : r.range.offset = p.range.offset) :
    pieces w g p (Direct.matrix w g r) = Direct.matrix w g p := by
  have e : (cache fun i => cache fun j => get9 (Direct.matrix w g p) i j) =
      Direct.matrix w g p := by simp only [get9,Direct.matrix,cache_ok]
  rw [← e]
  refine congrArg cache (funext fun i => congrArg cache (funext fun j => ?_))
  split
  · next h =>
    rw [show j = 0 from Fin.ext h]
    exact rim_eq w g p i
  · next hj =>
    split
    · next h =>
      rw [show i = 0 from Fin.ext h]
      exact (rim_eq w g p j).trans (transpose w g p j)
    · next hi => exact shared w g r p hs ho i j hi hj

theorem share_eq : share w g r p = ⟨Direct.matrix w g r,Direct.matrix w g p⟩ := by
  unfold share
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp only [pieces_eq w g r p h.1 h.2]
  · rfl

theorem tables_eq (a b : Prepared) (x y : Knots n Circle) (roles : Four Role) :
    tables a b x y w roles = Blaze.tables a b x y w roles := by
  simp only [tables,share_eq,Blaze.tables]
  rfl

end Twin

end N18.Radial.MidCalc
