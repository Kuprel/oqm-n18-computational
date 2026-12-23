import N18.Radial.ChartFirstMidpoint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Real Mesh Fixed Pay Fast.Refine


structure Fits (W : Spacing) (T : Tile) : Prop where
  dy : W.dy.interval.Holds (T.b-T.a)
  pos : 0 < W.cols
  dx : T.e-T.d = π/(W.cols:ℝ)
  ends : ∀ u, TrigAt (W.ends.get u) (chooseSide T.a T.b u)

theorem half_length (s : Bool) (a b : ℝ) :
    upperEnd s a b - lowerEnd s a b = (b-a)/2 := by
  cases s <;> simp [lowerEnd,upperEnd] <;> ring

variable {T : Tile} {W : Spacing}

theorem Fits.branch (h : Fits W T) (along s : Bool) :
    Fits (W.branch along s) (half T along s) := by
  cases along
  · refine ⟨h.dy,mul_pos h.pos (by decide : (0:ℤ)<2),?_,h.ends⟩
    change upperEnd s T.d T.e - lowerEnd s T.d T.e = π/((W.cols*2:ℤ):ℝ)
    rw [half_length,h.dx,div_div,Int.cast_mul,Int.cast_ofNat]
  · refine ⟨?_,h.pos,h.dx,?_⟩
    · change W.dy.half.interval.Holds (upperEnd s T.a T.b - lowerEnd s T.a T.b)
      rw [half_length,Fast.Word.half_ok]
      exact h.dy.half
    · have hm := midpoint_ok T.lat h.dy (p:=W.ends.f) (q:=W.ends.t) (h.ends false) (h.ends true)
      intro u
      simp only [Spacing.branch,half,if_true,Fast.save2_ok]
      cases s <;> cases u <;> first | exact h.ends false | exact h.ends true | exact hm

theorem sixth_ok {X : Fast.Word} {x : ℝ} (h : X.interval.Holds x) :
    (Spacing.sixth X).interval.Holds (x/6) := by
  have t := h.quo (by decide : (0:ℤ)<6)
  rw [Int.cast_ofNat] at t
  rw [Spacing.sixth,Fast.Word.pack_ok]
  exact t

theorem Fits.side (h : Fits W T) (s : Bool) :
    (W.side s).interval.Holds (cap (chooseSide T.a T.b s) (chooseSide T.a T.b (!s))) := by
  have u := (h.dy.mul (h.ends s).2).half
  have q := sixth_ok (X:=((W.ends.get s).z.prod W.dy).prod W.dy)
    (x:=sin (chooseSide T.a T.b s) * (T.b-T.a) * (T.b-T.a))
    (by rw [Fast.Word.prod_ok,Fast.Word.prod_ok]; exact ((h.ends s).1.mul h.dy).mul h.dy)
  have p := sub_pos.mpr T.vert
  cases s
  · have b := u.sub q
    simp only [chooseSide,Bool.false_eq_true,if_false] at b
    simp only [Spacing.side,cap,chooseSide,Bool.not_false,Bool.false_eq_true,if_false,if_true,
      Fast.Word.sub_ok,Fast.Word.half_ok,Fast.Word.prod_ok,abs_of_pos p]
    convert b using 1
    ring
  · have b := u.add q
    simp only [chooseSide,if_true] at b
    simp only [Spacing.side,cap,chooseSide,Bool.not_true,Bool.false_eq_true,if_false,if_true,
      Fast.Word.add_ok,Fast.Word.half_ok,Fast.Word.prod_ok,
      show T.a-T.b = -(T.b-T.a) by ring,abs_neg,abs_of_pos p]
    convert b using 1
    ring

theorem Fits.weight (h : Fits W T) (u v : Bool) :
    (T.node u v).limit ≤ mass (W.weight u) := by
  have c : 0 < (W.cols:ℝ) := Int.cast_pos.mpr h.pos
  have e : (T.e-T.d)/2/π = 1/((2*W.cols:ℤ):ℝ) := by
    rw [h.dx,Int.cast_mul,Int.cast_ofNat]
    have z := pi_pos
    field_simp
  let d : ℤ := 2*W.cols
  have z : 0 < d := mul_pos (by decide) h.pos
  have q := Lattice.Layout.cover_ok (W.side u).b z
  rw [Corner.limit,Tile.node,e,mul_one_div,mass_ok]
  exact le_trans (div_le_div_of_nonneg_right (h.side u).2 (Int.cast_pos.mpr z).le) q

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
