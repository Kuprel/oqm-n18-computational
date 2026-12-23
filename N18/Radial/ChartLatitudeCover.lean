import N18.Radial.ChartLatitudeRule
import N18.Radial.ChartFirstPays
import N18.Radial.ChartFirstAnisoNorth
import N18.Radial.ChartLatitudeSend

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First First.Rules North Fast.Refine.Latitude

variable {n : ℕ} {pay : ByRule.Rule n} {d : Fast.Refine.Floor} {D : First.Corners}
    {Q : Quad} {P : Plane} {W : Spacing} {T : Mesh.Tile}

theorem post_floor (hp : Pays pay) (h : Aligned Q P) (hw : Fits W T) (hd : Below d D)
    (g : Box.Pair) (B : Book n) :
    Paid T g P D B (floorPost pay W d Q B) := by
  obtain ⟨i,j,e,h⟩ := h
  unfold Marks at h
  have a : Settles T g (floorPlane P D) B (floorPost pay W d Q B) := by
    simp only [floorPost,Fast.save2_ok]
    apply send_ok hp _ _ _ _ _ _ (fun b => !b)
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

theorem post_price (hp : Pays pay) (h : Aligned Q P) (hw : Fits W T)
    (g : Box.Pair) (B : Book n) :
    Settles T g P B (pricePost pay W Q B) := by
  obtain ⟨i,j,e,h⟩ := h
  unfold Marks at h
  simp only [pricePost,Fast.save2_ok]
  exact send_ok hp _ _ _ _ _ _ Q.keep (fun u v => (h u v).encloses e W u)
    (fun u v => hw.weight u v) (fun u v => (h u v).lower Q.keep)

theorem choose_ok (hp : Pays pay) (h : Aligned Q P) (hw : Fits W T) (hd : Below d D)
    (g : Box.Pair) (B : Book n) :
    Paid T g P D B (pick pay W d Q B) := by
  rw [Fast.Refine.Latitude.pick]
  split
  · exact post_floor hp h hw hd g B
  exact paid_of_settles _ _ _ _ (post_price hp h hw g B)

theorem cut_ok (hp : Pays pay) (h : Aligned Q P) (hw : Fits W T) (hd : Below d D)
    (g : Box.Pair) (depth : ℕ) (B : Book n) :
    Paid T g P D B (cover pay depth W d Q B) := by
  induction depth generalizing B T P W Q d D with
  | zero => exact choose_ok hp h hw hd _ _
  | succ depth ih =>
    rw [cover]
    split
    · exact choose_ok hp h hw hd _ _
    · next a e =>
      exact Paid.join T g P D a
        (ih (h.branch a false) (hw.branch a false) (hd.branch a false) _)
        (ih (h.branch a true) (hw.branch a true) (hd.branch a true) _)


end Chart.Latitude
end
end N18.Interpolation.LabelLaw.Ball
