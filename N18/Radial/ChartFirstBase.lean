import N18.Radial.ChartFirstProcess

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Base
variable (L : Layout) (d : L.Sites → Bool → ℤ) (γ : ℝ)

def plane (v : L.Cells) : Plane where
  h i a b := L.response (L.location v a b) i.1 i.2
  v j a b := Fixed.real (d (L.location v a b) j)
  q a b := γ * Pay.target L (L.location v a b)

def atCell (v : L.Cells) (x : Table) :=
  (plane L d γ v).price (L.grid.tile v) v.1 x

def Lower (F : Field) :=
  ∀ v : L.Cells, ∀ R : Frame, (L.grid.tile v).owns R →
    max 0 ((L.grid.tile v).value ((plane L d 0 v).v false) R) +
    max 0 ((L.grid.tile v).value ((plane L d 0 v).v true) R) ≤
    F v.1.1 v.1.2 (latitude R) (longitude R)

theorem sum_base (f : L.Sites → ℝ) (x : Table) :
    (∑ v : L.Cells, value (L.grid.tile v) v.1 (fun a b => f (L.location v a b)) x) =
    L.weights.rule.evaluate (fun p => f p * L.weight p) x := by
  rw [Grid.Valid.rule,Mesh.Corners.eval]
  simp only [Fintype.sum_prod_type,Mesh.Corners.basis,Grid.corners,
    mul_div_cancel_right₀ _ (L.weights.positive _).ne',value,basis]
  rfl

theorem sum_features (i : Axis) (x : Table) :
    (∑ v : L.Cells, value (L.grid.tile v) v.1 ((plane L d γ v).h i) x) =
    feature L i x := sum_base L (fun k => L.response k i.1 i.2) x

theorem sum_discount (x : Table) :
    (∑ v : L.Cells, value (L.grid.tile v) v.1 ((plane L d γ v).q) x) =
    γ * size L x := by
  rw [show size L x = ∑ v : L.Cells, value (L.grid.tile v) v.1
      (fun a b => Pay.target L (L.location v a b)) x from
      (sum_base L (Pay.target L) x).symm]
  simp only [plane,value,mul_sum,mul_left_comm γ]

theorem sum_moments (E : Set Table) :
    (∑ v : L.Cells, (plane L d γ v).moments (L.grid.tile v) v.1 E) = selected L E := by
  funext i
  rw [Finset.sum_apply]
  simp only [Plane.moments]
  rw [← integral_finsetSum _ fun v _ => (value_int _ _ _).integrableOn]
  simp_rw [sum_features]
  rfl

end Base

namespace Base
variable {L : Layout} {d : L.Sites → Bool → ℤ} {γ : ℝ} {F : Field}

theorem Lower.sum (h : Lower L d F) :
    ∀ᵐ x ∂tableLaw, (∑ v : L.Cells, atCell L d γ v x) ≤ net L F γ x := by
  filter_upwards [Mesh.almost] with x hx
  obtain ⟨v,hv,unique⟩ := L.partition _ _ hx.height hx.longitude (x.1.2,x.2)
  have a : onTile (L.grid.tile v) v.1 x := hv
  simp only [atCell,Plane.price,sum_sub_distrib,sum_discount,net]
  refine sub_le_sub ?_ le_rfl
  rw [sum_eq_single v]
  · rw [value_at _ _ _ a,value_at _ _ _ a]
    have e := h v _ a.2
    have ea : x.1.2 = v.1.1 := congrArg Prod.fst a.1
    have eb : x.2 = v.1.2 := congrArg Prod.snd a.1
    simp only [realize,ea,eb]
    exact e
  · intro u _ hu
    have eu : ¬onTile (L.grid.tile u) u.1 x := fun k => hu (unique u k)
    rw [value_off _ _ _ eu,value_off _ _ _ eu,max_self,zero_add]
  · simp

theorem Lower.revenue (h : Lower L d F) (hi : Integrable (realize F) tableLaw)
    (E : Set Table) :
    (∑ v : L.Cells, (plane L d γ v).revenue (L.grid.tile v) v.1 E) ≤
      ∫ x in E, net L F γ x ∂tableLaw := by
  have k (v : L.Cells) : Integrable (atCell L d γ v) tableLaw := Plane.price_int _ _ _
  change (∑ v, ∫ x in E, atCell L d γ v x ∂tableLaw) ≤ _
  rw [← integral_finsetSum _ fun v _ => (k v).integrableOn]
  exact integral_mono_ae (integrable_finsetSum _ (fun v _ => k v)).integrableOn
    (hi.sub ((size_int L).const_mul γ)).integrableOn (ae_restrict_of_ae h.sum)

end Base

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
