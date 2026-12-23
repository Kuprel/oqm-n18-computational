import N18.Radial.ChartFirstInlandDesk

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def valid (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    test (First.Anisotropic.grid s w) B depth fuel

theorem ticket {p t : ℝ} (hp : p ∈ Icc (201/400:ℝ) (53/100))
    (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (hc : bias p ∈ Icc (rad B.c₀) (rad B.c₁)) (hy : t ∈ Icc (rad B.t₀) (rad B.t₁))
    (h : valid B s w depth fuel = true) :
    Aligned.Ticket Offers.highPairs (bias p/(3/50)) (surface high (3/50) (bias p) t) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,_⟩,hl⟩,hv⟩ := h
  obtain ⟨n,v,hh⟩ := extract hv hr
  let L := First.Anisotropic.grid s w
  let F := Batch.innerEngine.formula B
  let S := Fixed.Series.stride B
  have f : F.Holds u Records.high (3/50) Offers.highPairs := Batch.Engine.inner.formula_ok hr
  have e := Fixed.Series.stride_ok hl hr
  have hg := bias_between place e
  have phase : B.polar = true ↔ 99/100 ≤ t := hr.1 ▸ place.1
  let V := Fast.Refine.Latitude.post (Fast.PriceRows.table v)
  refine ⟨L,s,n+1,depth,Chart.Latitude.Cover.weight (slopes B) u.bias.1,Chart.Latitude.Cover.table (slopes B) u.bias.1,
    North.compute L F S u,V,_,First.Anisotropic.spacing w hs,
    Tiny.sparse_ok (innerRates_ok hg) Tiny.source_high,?_,
    ground (C:=(B.c₀,B.c₁)) (T:=(B.t₀,B.t₁)) hp ht phase hc hy hg.1,
    weight_nn _ _,weight_ok _ _,post_pays _,?_⟩
  · obtain ⟨x,y,ax,ay,_,eq⟩ := place.applies ht high (((3/50 : ℚ)) : ℝ)
    norm_num at eq
    rw [North.compute_ok,← eq]
    have j := box_lower (L:=L) high_match (by norm_num) f e ax ay
    norm_num at j
    exact j
  · simp only [Fast.Refine.Latitude.runs,sheet_eq,
      Fast.PriceRows.Layout.board_eq,Fast.fresh_ok] at hh
    unfold Aligned.verify Base.prepare
    exact score_ok hh s

theorem paid {p t : ℝ} {E : Set Frame} (h₀ : 1/2 ≤ p)
    (hp : p ∈ Icc (201/400:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1)
    (h : valid B s w depth fuel = true)
    (hi : B.owns (bias p) t) (he : Shape E) : Offers.paid h₀ hp.2 ht E := by
  have hb : B.valid = true := by
    simp only [valid,Bool.and_eq_true] at h
    exact h.1.1.2
  obtain ⟨u,hr,place⟩ := Chart.Series.Block.place hb hi
  exact Offers.paid_of_meets he.1
    ((ticket hp ht place hr hi.2.1 hi.1 h).apply (inner_model h₀ hp.2 ht) he)

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball
