import N18.Radial.ChartMidTill
import N18.Radial.ChartMidTableauProof

namespace N18.Radial.Fast.Refine.Latitude.Till

open Porch (Saved)

theorem weight_eq (p : Saved) : weight p.point.data p.a p.b = p.point.data := by
  unfold weight
  split
  · next h =>
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp h
    rw [Timber.unpack_row p.ha h₁,Timber.unpack_row p.hb h₂]
  · rfl

theorem put_eq (p : Saved) (s : Two ℤ) : (put p s).view = Depot.assign p s := by
  apply Timber.saved_eq
  simp only [put,Corner.view,weight_eq,Depot.assign]

theorem lift_eq (p : Saved) : (lift p).view = p := by
  rw [lift,put_eq]
  rfl

theorem middle_eq (x y : Corner) : (middle x y).view = Plain.middle x.view y.view := by
  rw [middle]
  split
  · next h =>
    have g : x.view.a.valid = true ∧ y.view.a.valid = true ∧
        x.view.b.valid = true ∧ y.view.b.valid = true := h
    rw [Plain.middle,dif_pos g]
    apply Timber.saved_eq
    simp only [Corner.view,weight,h.1,h.2.2.1,Bool.and_self,↓reduceIte]
    rfl
  · exact lift_eq _

end N18.Radial.Fast.Refine.Latitude.Till
