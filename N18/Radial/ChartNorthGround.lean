import N18.Radial.ChartNorthDeck
import N18.Radial.ChartNorthFloor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First


variable {F : Field} {L : Layout} {a : Fin 13 → ℝ} {d : L.Sites → Bool → ℤ}

/-- A lower bound for every point of each cell, independent of longitude. -/
def Ground (L : Layout) (a : Fin 13 → ℝ) (F : Field) :=
  ∀ v : L.Cells, ∀ R : Frame, (L.grid.tile v).owns R → Interior R →
    (if v.1.1 && v.1.2 then a v.2.1.1 * Hats.height R else 0) ≤
      F v.1.1 v.1.2 (latitude R) (longitude R)

theorem outer_ground {p t : ℝ} (hp : 53/100 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) {l : ℝ} (hl : l ≤ bias p) :
    Ground L (fun _ => 157/100*l) (surface wide (7/100) (bias p) t) := by
  intro v R _ hR
  split
  · next h =>
      obtain ⟨hs,hb⟩ := Bool.and_eq_true_iff.mp h
      rw [hs,hb]
      exact outer_floor ht hR hp hq hl
  exact add_nonneg (le_max_left _ _) (le_max_left _ _)

def localBest (L : Layout) (d : L.Sites → Bool → ℤ) (a : Fin 13 → ℝ) (v : L.Cells) :=
  let T := L.grid.tile v
  best T v.1 (Base.plane L d 0 v) (deck T v.1 (a v.2.1.1))

theorem local_sum (h : Base.Lower L d F) (e : Ground L a F) (ha : ∀ i, 0 ≤ a i) :
    ∀ᵐ x ∂tableLaw, (∑ v : L.Cells, localBest L d a v x) ≤ realize F x := by
  filter_upwards [Mesh.almost] with x hx
  obtain ⟨v,hv,unique⟩ := L.partition _ _ hx.height hx.longitude (x.1.2,x.2)
  have u : onTile (L.grid.tile v) v.1 x := hv
  rw [sum_eq_single v]
  · have eq : value (L.grid.tile v) v.1 (Base.plane L d 0 v).q x = 0 := by
      simp [Base.plane,value]
    simp only [localBest,best,Plane.price,eq,sub_zero]
    have ea : x.1.2 = v.1.1 := congrArg Prod.fst u.1
    have eb : x.2 = v.1.2 := congrArg Prod.snd u.1
    simp only [realize,ea,eb,value_at _ _ _ u]
    exact max_le (h v _ u.2) ((deck_value (ha _) u.2 v.1).trans (e v _ u.2 hx))
  · exact fun j _ hj => best_off _ _ _ _ (fun k => hj (unique j k))
  · simp

theorem revenue (h : Base.Lower L d F) (e : Ground L a F) (ha : ∀ i, 0 ≤ a i)
    (hi : Integrable (realize F) tableLaw) (E : Set Table) :
    (∑ v : L.Cells, ∫ x in E, localBest L d a v x ∂tableLaw) ≤
      ∫ x in E, realize F x ∂tableLaw := by
  have k (v : L.Cells) : Integrable (localBest L d a v) tableLaw := best_int _ _ _ _
  rw [← integral_finsetSum _ fun v _ => (k v).integrableOn]
  exact integral_mono_ae (integrable_finsetSum _ (fun v _ => k v)).integrableOn
    hi.integrableOn (ae_restrict_of_ae (local_sum h e ha))

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
