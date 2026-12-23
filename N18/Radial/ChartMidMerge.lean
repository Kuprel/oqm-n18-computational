import N18.Radial.ChartMidLocal

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


namespace Local

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → V n} {G H J : Rect n n} {A B C ε δ η : ℝ} {w : V n}
    {s t : Set Ω}

theorem congr (h : Local μ f G w A ε) (e : f =ᵐ[μ] g) : Local μ g G w A ε := by
  have p (i j) : (fun x => f x i * f x j) =ᵐ[μ] fun x => g x i * g x j := by
    filter_upwards [e] with x hx
    rw [hx]
  refine ⟨fun i => (h.finite i).congr (e.mono fun x hx => congrFun hx _),
    fun i j => (h.products i j).congr (p i j),h.area,h.error,?_,?_,h.size⟩
  · intro i j
    rw [← integral_congr_ae (p i j)]
    exact h.entries i j
  · filter_upwards [h.unity,e] with x hx ex
    rwa [← ex]

theorem changeGram (h : Local μ f G w A ε) (hb : 0 < B) (hd : 0 ≤ δ)
    (e : ∀ i j, A*ε + |A*G i j - B*H i j| ≤ B*δ) :
    Local μ f H w B δ := by
  refine ⟨h.finite,h.products,hb,hd,?_,h.unity,h.size⟩
  intro i j
  exact (abs_sub_le _ (A*G i j) _).trans
    ((add_le_add (h.entries i j) le_rfl).trans (e i j))

theorem merge (h : Local (μ.restrict s) f G w A ε)
    (k : Local (μ.restrict t) f H w B δ) (hst : Disjoint s t) (ht : MeasurableSet t)
    (hc : 0 < C) (he : 0 ≤ η)
    (e : ∀ i j, (A*ε + B*δ) + |A*G i j + B*H i j - C*J i j| ≤ C*η) :
    Local (μ.restrict (s ∪ t)) f J w C η := by
  refine ⟨fun i => integrableOn_union.mpr ⟨h.finite i,k.finite i⟩,
    fun i j => integrableOn_union.mpr ⟨h.products i j,k.products i j⟩,
    hc,he,?_,(ae_restrict_union_iff _ _ _).mpr ⟨h.unity,k.unity⟩,h.size⟩
  intro i j
  rw [setIntegral_union hst ht (h.products i j) (k.products i j)]
  refine (abs_sub_le _ (A*G i j+B*H i j) _).trans
    ((add_le_add ?_ le_rfl).trans (e i j))
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h.entries i j) (k.entries i j))

end Local

end Moment
end
end N18.Interpolation.Shells
