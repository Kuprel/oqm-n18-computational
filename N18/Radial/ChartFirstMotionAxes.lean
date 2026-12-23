import N18.Radial.ChartFirstMotion
import N18.Radial.ChartFirstTargetProof

namespace N18.Radial.Fast.ShortProduct.Sparse

open Refine Refine.Locked

variable {F : Frame}

theorem still_planar (h : check F = true) (j : Bool) : Rest F (true,j) := by
  simp only [check,Bool.and_eq_true] at h
  have e : spatial F j = true := by
    cases j
    · exact h.1.1.1.1.1
    · exact h.1.1.1.1.2
  simp only [spatial,Bool.and_eq_true] at e
  rcases e with ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩
  exact ⟨FixedTilt.eq_zero a,FixedTilt.eq_zero b,FixedTilt.eq_zero c,FixedTilt.eq_zero d,
    by simp [Sizes.dc,gate],FixedTilt.eq_zero f,FixedTilt.eq_zero g,by simp⟩

theorem planar_eq (h : check F = true) (y p x : Word) (j : Bool) :
    extract (F.refresh y p x) (true,j) = (motion F y p x).planar.get j := by
  change _ = (Static.axes F y p x).get j
  rw [Static.axes_eq]
  have r := still_planar h j
  cases j <;>
    simp only [extract,Frame.refresh,precalc_ok,save4_ok,Band.live,Band.directionsAt,
      Band.spatial,Band.ddz,Sizes.da,Sizes.dp,gate,Prod.mk.injEq,Bool.false_eq_true,
      Bool.true_eq_false,and_false,if_true,if_false,
      r.speed,r.ddh,r.ddu,FixedTilt.times_zero,zero_prod,add_zero_zero] <;> rfl

theorem zero_add_sum (u v : Word) : Word.zero.add (u.add v) = u.add v := by
  calc
    _ = Word.encode (Word.zero.add (u.add v)).interval := (Static.add_repr _ _).symm
    _ = Word.encode (u.add v).interval := by
      rw [Word.add_ok,Word.zero_ok]
      simp only [N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Interval.add,
        N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Interval.block,zero_mul,zero_add]
    _ = _ := Static.add_repr _ _

def pick (G : Geometry) (j : Bool) : Shift :=
  let i := (false,j)
  ⟨G.dx i,G.ddx i i,if j then G.dw i else G.dc i,G.du i,G.ddu i i⟩

theorem polar_eq (F : Frame) (y p x : Word) (j : Bool) :
    pick (F.refresh y p x) j = (motion F y p x).polar.get j := by
  cases j <;>
    simp only [pick,motion,Frame.refresh,precalc_ok,save4_ok,save2_ok,Band.live,Band.directionsAt,
      Band.spatial,Band.middle,Sizes.da,Sizes.dp,Sizes.dc,gate,Prod.mk.injEq,Bool.false_eq_true,
      Bool.true_eq_false,and_self,and_true,and_false,if_true,if_false,normal_eq,mul_eq,
      FixedTilt.times_zero,zero_prod,add_zero_zero,sub_zero_zero,Static.zero_add_prod,zero_add_sum]

end N18.Radial.Fast.ShortProduct.Sparse
