import N18.Radial.ChartFirstLocked
import N18.Radial.ChartFirstPackedGroup

namespace N18.Radial.Fast.Refine.Locked

theorem zero_prod (x : Word) : Word.zero.prod x = Word.zero := by
  simp only [Word.prod,show Word.zero.isZero = true from rfl,Bool.true_or,if_true]

theorem add_zero_zero : Word.zero.add Word.zero = Word.zero := rfl
theorem sub_zero_zero : Word.zero.sub Word.zero = Word.zero := rfl

structure Rest (F : Frame) (i : Pair) : Prop where
  speed : F.v i = Word.zero
  ddh : F.h i i = Word.zero
  ddu : F.u i i = Word.zero
  ddw : F.w i i = Word.zero
  dc : F.B.w.dc i = Word.zero
  dw : F.dw i = Word.zero
  du : F.du i = Word.zero
  flat : i.1 = false → F.dz i = Word.zero

variable {F : Frame}

theorem still (h : locked F = true) (i : Pair) : Rest F i := by
  have v : idle F i = true := by
    simp only [locked,Bool.and_eq_true] at h
    rcases i with ⟨_|_,_|_⟩
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  simp only [idle,Bool.and_eq_true] at v
  rcases v with ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,z⟩
  refine ⟨FixedTilt.eq_zero a,FixedTilt.eq_zero b,FixedTilt.eq_zero c,FixedTilt.eq_zero d,
    FixedTilt.eq_zero e,FixedTilt.eq_zero f,FixedTilt.eq_zero g,?_⟩
  intro hi
  rw [hi,Bool.false_or] at z
  exact FixedTilt.eq_zero z

def extract (G : Geometry) (i : Pair) := Axis.mk (G.dx i) (G.ddx i i) (G.dz i) (G.ddz i i)
def blank : Axis := ⟨Word.zero,Word.zero,Word.zero,Word.zero⟩

theorem axes_ok (h : locked F = true) (y p x : Word) (i : Pair) :
    extract (F.refresh y p x) i = if i.1 then (axes F y p x).get i.2 else blank := by
  have r := still h i
  rcases i with ⟨_|_,_|_⟩
  all_goals
    simp only [extract,Frame.refresh,precalc_ok,save4_ok,Band.live,Band.directionsAt,
      Band.spatial,Band.ddz,Sizes.da,Sizes.dp,gate,Prod.mk.injEq,Bool.false_eq_true,
      Bool.true_eq_false,and_self,and_true,and_false,if_true,if_false,
      r.speed,r.ddh,r.ddu,FixedTilt.times_zero,zero_prod,add_zero_zero,sub_zero_zero]
  · rw [r.flat rfl]
    rfl
  · rw [r.flat rfl]
    rfl
  · rfl
  · rfl

end N18.Radial.Fast.Refine.Locked
