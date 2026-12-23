import N18.Radial.ChartMidRaster
import N18.Radial.ChartMidDenseProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast (Cache cache cache_ok save2_ok)
noncomputable section


open N18.Interpolation.LabelLaw.Ball.Chart.Mid

theorem product_comm (a b : ℤ) : product a b = product b a := by
  unfold product
  dsimp only
  by_cases h : a.natAbs < 576460752303423488 ∧ b.natAbs < 576460752303423488
  · rw [if_pos h,if_pos h.symm,nat_product h.1 h.2,nat_product h.2 h.1,Nat.mul_comm]
    rw [show ∀ u v : Bool, (u == v) = (v == u) by decide]
  · rw [if_neg h,if_neg (mt And.symm h),mul_comm]

theorem symmetric9_eq {n : ℕ} (w : Cache n ℤ) (p : Grid n Packed) :
    symmetric9 w p = matrix9 w p := by
  have e (i j : Fin 9) (x : Packed) : gramEntry x j i = gramEntry x i j := by
    rw [gramEntry,gramEntry,product_comm (x.2.get j)]
  have eq (i j : Fin 9) :
      (fun k s l b => gramEntry (cell p k s l b) j i) =
      (fun k s l b => gramEntry (cell p k s l b) i j) := by
    funext k s l b
    exact e _ _ _
  simp only [symmetric9,matrix9,get9,cache_ok]
  refine congrArg cache (funext fun i => congrArg cache (funext fun j => ?_))
  split
  · rfl
  · next h => rw [if_pos (lt_of_not_ge h).le,eq]

theorem Role.fast_eq {n : ℕ} (r : Role) (w : Cache n ℤ) (p : Grid n SamplePoint) :
    r.fast w p = r.compute w p := symmetric9_eq _ _

def Raster.rays (U : Raster) : Rays := ⟨U.axis.get,U.key,U.read⟩

def Raster.ofSite (w : Site) := Raster.make (w.axisWords true) (w.axisWords false) beam

theorem Raster.valid (w : Site) : (ofSite w).rays.Valid w := by
  refine ⟨fun a => ?_,fun i hi => ?_,fun a i hi => ?_⟩
  · simp only [rays,ofSite,make,save2_ok]
    cases a <;> rfl
  · simp only [rays,key,ofSite,make,dif_pos (show i<4097 by omega),cache_ok]
  · simp only [rays,read,ofSite,make,dif_pos (show i<4097 by omega),save2_ok]
    cases a <;> simp only [Bool.false_eq_true,if_true,if_false,cache_ok] <;> rfl

def Corners.joint (J : Corners) : Limit.Joint := ⟨J.ac.get,J.ad.get,J.bc.get,J.bd.get⟩

def panel (L : Strip) (E : Edges) :=
  corners L.steps (circular E.a) (circular E.b) (circular E.c) (circular E.d)

theorem panel_ok (L : Strip) (E : Edges) :
    (panel L E).joint = Limit.joint L E := rfl

end
end N18.Radial.MidCalc
