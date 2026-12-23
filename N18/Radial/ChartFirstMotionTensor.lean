import N18.Radial.ChartFirstMotionAxes

namespace N18.Radial.Fast.ShortProduct.Sparse

open Refine Refine.Locked

variable {F : Frame}

theorem plane_eq (h : check F = true) (y p x : Word) (B : Triple Partials)
    (P : Partials) (j : Bool) :
    Static.bend ((motion F y p x).planar.get j) P.x P.xx B.lat.v B.lat.x =
      diagonal (F.refresh y p x) B P (true,j) := by
  rw [← planar_eq h]
  have r := still_planar h j
  have a : (F.refresh y p x).dc (true,j) = Word.zero := r.dc
  have b : (F.refresh y p x).dw (true,j) = Word.zero := r.dw
  have c : (F.refresh y p x).du (true,j) = Word.zero := r.du
  have d : (F.refresh y p x).ddw (true,j) (true,j) = Word.zero := r.ddw
  have e : (F.refresh y p x).ddu (true,j) (true,j) = Word.zero := r.ddu
  simp only [Static.bend,extract,diagonal,slope,rate,swing,a,b,c,d,e,mul_eq,
    FixedTilt.times_zero,zero_prod,add_zero_zero,Static.zero_add_prod,Static.add_zero,
    Static.prod_zero]

theorem shift_eq (h : check F = true) (y p x : Word) (B : Triple Partials)
    (P : Partials) (j : Bool) :
    let z := motion F y p x
    let v := bend (z.polar.get j) j B.axis P
    (if j then v.add (mul P.w z.ddw) else v) =
      diagonal (F.refresh y p x) B P (false,j) := by
  simp only [← polar_eq]
  simp only [check,Bool.and_eq_true] at h
  have a : (F.refresh y p x).dw (false,false) = Word.zero := FixedTilt.eq_zero h.1.1.1.2
  have b : (F.refresh y p x).ddw (false,false) (false,false) = Word.zero := FixedTilt.eq_zero h.1.1.2
  have c : (F.refresh y p x).dz (false,true) = Word.zero := FixedTilt.eq_zero h.1.2
  have d : (F.refresh y p x).dz (false,false) = Word.zero := FixedTilt.eq_zero h.2
  have e : (F.refresh y p x).dc (false,true) = Word.zero := rfl
  have f : (F.refresh y p x).ddz (false,j) (false,j) = Word.zero := by
    simp only [Frame.refresh,Band.ddz,Sizes.da,gate,Prod.mk.injEq,Bool.false_eq_true,
      false_and,if_false,FixedTilt.times_zero]
  cases j <;>
    simp only [bend,pick,diagonal,slope,rate,swing,a,b,c,d,e,f,mul_eq,
      Bool.false_eq_true,if_true,if_false,FixedTilt.times_zero,add_zero_zero,
      Static.zero_add_prod,Static.add_zero,Static.prod_zero]
  rfl

theorem by_plane (d : Motion) (B : Triple Partials) (P : Partials) (j : Bool) :
    at4 (tensor d B P) (true,j) = Static.bend (d.planar.get j) P.x P.xx B.lat.v B.lat.x := by
  cases j <;> rfl

theorem by_shift (d : Motion) (B : Triple Partials) (P : Partials) (j : Bool) :
    at4 (tensor d B P) (false,j) =
      let v := bend (d.polar.get j) j B.axis P
      if j then v.add (mul P.w d.ddw) else v := by
  cases j <;> simp only [at4,tensor,Two.get,if_true,if_false,Bool.false_eq_true]

theorem tensor_eq (h : check F = true) (y p x : Word) (B : Triple Partials)
    (P : Partials) (i : Pair) :
    at4 (tensor (motion F y p x) B P) i = Target.coeff (F.refresh y p x) B P i := by
  rw [Target.coeff_eq]
  rcases i with ⟨_|_,j⟩
  · rw [by_shift]
    exact shift_eq h y p x B P j
  · rw [by_plane]
    exact plane_eq h y p x B P j

end N18.Radial.Fast.ShortProduct.Sparse
