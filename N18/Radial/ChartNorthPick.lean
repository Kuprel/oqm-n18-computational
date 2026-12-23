import N18.Radial.ChartNorthBest
import N18.Radial.ChartNorthRefine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Real Mesh Finset Bank Pay Fast.Refine First


def floorPlane (P : Plane) (D : First.Corners) : Plane :=
  ⟨P.h,fun a => if a then fun _ _ => 0 else D,P.q⟩

theorem floorPlane_le (T : Tile) (g : Box.Pair) (P : Plane) (D : First.Corners) (x : Table) :
    (floorPlane P D).price T g x ≤ best T g P D x := by
  have h : value T g (fun _ _ => 0) x = 0 := by simp [value]
  simp only [floorPlane,Plane.price,best,Bool.false_eq_true,if_true,if_false,h,max_self,add_zero]
  rcases le_total (value T g D x) 0 with e|e
  · rw [max_eq_left e]
    apply le_trans _ (le_max_left _ _)
    exact sub_le_sub (add_nonneg (le_max_left _ _) (le_max_left _ _)) le_rfl
  · rw [max_eq_right e]
    exact le_max_right _ _

def Below (d : Fast.Refine.Floor) (D : First.Corners) :=
  ∀ u v, Fixed.real (d.get u) ≤ D u v

variable {d : Fast.Refine.Floor} {D : First.Corners}

theorem Below.branch (h : Below d D) (a s : Bool) :
    Below (d.branch a s) (halfSample D a s) := by
  intro u v
  cases a
  · simp only [Floor.branch,halfSample,midpointSample,Bool.false_eq_true,if_false]
    by_cases e : v = s
    · subst v
      cases s <;> exact h _ _
    simp only [e,if_false]
    linarith only [h u false,h u true]
  · simp only [Floor.branch,halfSample,midpointSample,if_true,Fast.save2_ok]
    by_cases e : u = s
    · subst u
      cases s
      · exact h false v
      · exact h true v
    simp only [e,if_false]
    exact (mean_bounds d.f d.t).1.trans
      (div_le_div_of_nonneg_right (add_le_add (h false v) (h true v)) (by norm_num))

variable {Q : Quad} {P : Plane} {W : Spacing} {T : Mesh.Tile} {n : ℕ}

theorem use_floor (h : Aligned Q P) (hw : Fits W T) (hd : Below d D)
    (g : Box.Pair) (V : Fast.Sheet (n+1)) (B : Book (n+1)) :
    Paid T g P D B (Q.fromFloor V W d B) := by
  obtain ⟨i,j,e,h⟩ := h
  unfold Marks at h
  have a : Settles T g (floorPlane P D) B (Q.fromFloor V W d B) := by
    simp only [Quad.fromFloor,Fast.save2_ok]
    apply issue_ok _ _ _ _ _ _ _ (fun b => !b)
    · exact fun u v => (h u v).encloses e W u
    · exact fun u v => hw.weight u v
    · intro u v
      rw [Fixed.real_sub]
      simp only [floorPlane,Plane.minorant,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        if_true,if_false,add_zero]
      exact sub_le_sub (hd u v) (h u v).fee
  intro E
  exact (a E).mono (integral_mono ((floorPlane P D).price_int T g).integrableOn
    (best_int T g P D).integrableOn (floorPlane_le _ _ _ _))

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
