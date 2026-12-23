import N18.Radial.ChartInnerFirst

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Series Threshold N18.Interpolation.LabelLaw.Ball.Offers

/-- On the open bias range above 1/200 only cells whose upper endpoint exceeds
5000 millionths can be selected. Their lower endpoints may still lie below 5000. -/
def Selected : Prop :=
  Through innerFirst fun _ u => 5000 < u.bias.2 →
    (u.panel high (3/50)).Margins highPairs (27/2000) (9/200)

namespace Selected

theorem above {u : Cell} {B : Block} {c t : ℝ}
    (hu : Range u B) (hv : Place u c t) (hb : 1/200 < c) : 5000 < u.bias.2 := by
  obtain ⟨_,x,_,hx,_,ex,_⟩ := hv
  have he : c ≤ rad u.bias.2 := by
    rw [← ex, Cell.C]
    exact (Curvature.coordinate_mem (sub_nonneg.mp hu.2.2.2.1.1) hx).2
  by_contra! e
  have h : rad u.bias.2 ≤ rad 5000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num)
  exact (not_le.mpr hb) (he.trans (h.trans (by norm_num [rad])))

theorem select {P : Series.Plan} {test : Block → Cell → Prop} {lo hi : ℕ}
    (h : Through P fun B u => 5000 < u.bias.2 → test B u)
    (hg : P.valid 0 1000000 lo hi = true)
    {t c : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (rad lo) (rad hi))
    (hb : 1/200 < c) : ∃ B u, Place u c t ∧ test B u := by
  have g : Through P fun B u => Range u B ∧ (5000 < u.bias.2 → test B u) :=
    fun B hB v u hu => ⟨hu,h B hB v u hu⟩
  obtain ⟨B,u,hv,hu,m⟩ := Through.apply g hg ht hc
  exact ⟨B,u,hv,m (above hu hv hb)⟩

set_option maxRecDepth 8192 in
theorem paid (h : Selected) {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) (hb : 1/200 < bias p) :
    BySize (Offers.paid hp hq ht) (27/2000) (9/200) := by
  have hc : bias p ∈ Icc (rad 0) (rad 60000) := by
    norm_num [rad,bias]
    constructor <;> linarith
  have M : Model highPairs (bias p/(3/50)) (required hp hq (tilt t ht))
      (surface high (3/50) (bias p) t) := inner_model hp hq ht
  intro E hr hs
  apply Offers.paid_of_meets hr
  intro A ha he
  apply (M.deficit_le ha).mp
  obtain ⟨_,v,hv,z⟩ := select
    (test := fun _ u => (u.panel high (3/50)).Margins highPairs (27/2000) (9/200))
    h innerFirst_valid ht hc hb
  obtain ⟨x,y,hx,hy,hr',hf⟩ := hv.applies ht high (3/50)
  rw [← hr',← hf]
  rw [← he] at hs
  exact z.bound hx hy ha hs

end Selected
end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
