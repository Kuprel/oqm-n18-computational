import N18.Radial.ChartMidDispatchProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.DispatchCertificate
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w : ℕ}

/-- The exact tests needed at the two bias endpoints. Each endpoint may use
its own subdivision depth and its own assignment rule. -/
def Valid (B : Chart.Series.Block) (s w : ℕ) : Prop :=
  0 < s ∧ B.valid = true ∧ Fixed.Series.limits B = true ∧
  ∀ {u}, Chart.Series.Range u B → ∀ q, q = u.bias.1 ∨ q = u.bias.2 →
    let L := First.Anisotropic.grid s w
    q ≤ 60000 ∧ ∃ dep : ℕ,
      Fast.Refine.Latitude.Dispatch.ValidRule (r:=L.rows) (c:=L.cols)
        ⟨Fast.PriceRows.Layout.board L,sheet L B u,Base.vertical L,Fast.Word.zero,false,dep⟩
        (Chart.Latitude.Cover.table (slopes B) u.bias.1)
        (allowance (Fast.PriceRows.Layout.board L)) (quote (q,q))

theorem ticket (q : ℕ) (hq : q = u.bias.1 ∨ q = u.bias.2) {p t : ℝ} (hp : p ∈ Icc (201/400:ℝ) (53/100))
    (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (hc : bias p ∈ Icc (rad B.c₀) (rad B.c₁)) (hy : t ∈ Icc (rad B.t₀) (rad B.t₁))
    (h : DispatchCertificate.Valid B s w) :
    rad q/(3/50) ∈ Icc (0:ℝ) 1 ∧ Aligned.Ticket Offers.highPairs (rad q/(3/50)) (surface high (3/50) (bias p) t) := by
  simp only [Valid] at h
  obtain ⟨hs,_,hl,hv⟩ := h
  obtain ⟨h₆,dep,n,V,v,hh⟩ := hv hr q hq
  refine ⟨?_,?_⟩
  · have e : (q:ℝ) ≤ 60000 := by exact_mod_cast h₆
    rw [mem_Icc]
    unfold rad
    constructor <;> linarith only [e,Nat.cast_nonneg (α:=ℝ) q]
  let L := First.Anisotropic.grid s w
  let F := Batch.innerEngine.formula B
  let S := Fixed.Series.stride B
  have f : F.Holds u Records.high (3/50) Offers.highPairs := Batch.Engine.inner.formula_ok hr
  have e := Fixed.Series.stride_ok hl hr
  have hg := bias_between place e
  have phase : B.polar = true ↔ 99/100 ≤ t := hr.1 ▸ place.1
  refine ⟨L,s,n,dep,Chart.Latitude.Cover.weight (slopes B) u.bias.1,Chart.Latitude.Cover.table (slopes B) u.bias.1,
    North.compute L F S u,V,_,First.Anisotropic.spacing w hs,
    Tiny.sparse_ok (innerRates_ok (show rad q ∈ Icc (rad q) (rad q) from ⟨le_rfl,le_rfl⟩)) Tiny.source_high,?_,
    ground (C:=(B.c₀,B.c₁)) (T:=(B.t₀,B.t₁)) hp ht phase hc hy hg.1,
    weight_nn _ _,weight_ok _ _,v,?_⟩
  · obtain ⟨x,y,ax,ay,_,eq⟩ := place.applies ht high (((3/50 : ℚ)) : ℝ)
    norm_num at eq
    rw [North.compute_ok,← eq]
    have j := box_lower (L:=L) high_match (by norm_num) f e ax ay
    norm_num at j
    exact j
  · simp only [sheet_eq,
      Fast.PriceRows.Layout.board_eq,Fast.fresh_ok] at hh
    unfold Aligned.verify Base.prepare
    exact score_ok hh s

theorem paid {p t : ℝ} {E : Set Frame} (h₀ : 1/2 ≤ p)
    (hp : p ∈ Icc (201/400:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1)
    (h : DispatchCertificate.Valid B s w)
    (hi : B.owns (bias p) t) (he : Shape E) : Offers.paid h₀ hp.2 ht E := by
  have hb : B.valid = true := by
    simp only [Valid] at h
    exact h.2.1
  obtain ⟨u,hr,place⟩ := Chart.Series.Block.place hb hi
  obtain ⟨hl,l⟩ := ticket u.bias.1 (Or.inl rfl) hp ht place hr hi.2.1 hi.1 h
  obtain ⟨hu,r⟩ := ticket u.bias.2 (Or.inr rfl) hp ht place hr hi.2.1 hi.1 h
  have hc := bias_between place (Fixed.Series.stride_ok (by
    simp only [Valid] at h
    exact h.2.2.1) hr)
  apply Offers.paid_of_meets he.1
  apply Aligned.bothEnds l r hl hu _ (inner_model h₀ hp.2 ht) he
  exact ⟨div_le_div_of_nonneg_right hc.1 (by norm_num),div_le_div_of_nonneg_right hc.2 (by norm_num)⟩

theorem lift (pass : DispatchCertificate.Valid B s w) :
    Area.Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  intro p t E hp h ht r k he
  exact paid hp h ht pass ⟨r.1,k,r.2⟩ he

end Chart.First.Inland.DispatchCertificate
end
end N18.Interpolation.LabelLaw.Ball
