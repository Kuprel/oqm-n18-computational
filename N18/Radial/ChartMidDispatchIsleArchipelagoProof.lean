import N18.Radial.ChartMidDispatchIsleArchipelago

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Archipelago
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


open Canyon (Recipe)

variable {z : Recipe} {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel n den : ℕ}

theorem ticket {part piece : ℕ} (q : ℕ)
    (hq : q = (Slices.Patch.market u.bias part n).1 ∨ q = (Slices.Patch.market u.bias part n).2) {p t : ℝ} (hp : p ∈ Icc (201/400:ℝ) (53/100))
    (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (hc : bias p ∈ Icc (rad B.c₀) (rad B.c₁)) (hy : t ∈ Icc (rad B.t₀) (rad B.t₁))
    {x y : ℝ} (ax : x ∈ Icc (0:ℝ) 1) (ay : y ∈ Icc (0:ℝ) 1)
    (eq : (u.panel high (3/50)).surface x y = surface high (3/50) (bias p) t)
    (hj : part < n) (hpce : piece < den)
    (seg : Slices.Patch.Within ⟨part,n,piece,den⟩ x y)
    (hg : bias p ∈ Icc (rad (Slices.Patch.market u.bias part n).1)
      (rad (Slices.Patch.market u.bias part n).2))
    (h : trellised z B s w depth fuel n den = true) :
    rad q/(3/50) ∈ Icc (0:ℝ) 1 ∧ IsleFinance.Ticket Offers.highPairs (rad q/(3/50)) (surface high (3/50) (bias p) t) := by
  simp only [trellised,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hs,_,_⟩,_⟩,hl⟩,hv⟩ := h
  obtain ⟨h₆,qz,size,V,v,eqX,hh⟩ := extract q hq hv hr hj hpce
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
  have phase : B.polar = true ↔ 99/100 ≤ t := hr.1 ▸ place.1
  refine ⟨L,qz,s,size,depth,Peak.weight (slopes B) (Slices.Patch.market u.bias part n).1,Peak.table (slopes B) (Slices.Patch.market u.bias part n).1,
    Slices.Patch.assembled L u ⟨part,n,piece,den⟩ (Fast.board L) (Fast.data L F S),V,_,First.Anisotropic.spacing w hs,
    Tiny.sparse_ok (innerRates_ok (show rad q ∈ Icc (rad q) (rad q) from ⟨le_rfl,le_rfl⟩)) Tiny.source_high,?_,
    Peak.ground (C:=(B.c₀,B.c₁)) (T:=(B.t₀,B.t₁)) hp ht phase hc hy hg.1,
    Peak.weight_nn _ _,Peak.weight_ok _ _,v,eqX,?_⟩
  · rw [Slices.Patch.assembled_ok,← eq]
    have j := Slices.Patch.lower (L:=L) high_match (by norm_num) f e ax ay seg
    norm_num at j
    exact j
  · unfold IsleFinance.verify Base.prepare
    exact score_ok hh s

theorem paid {p t : ℝ} {E : Set Frame} (h₀ : 1/2 ≤ p)
    (hp : p ∈ Icc (201/400:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1)
    (h : trellised z B s w depth fuel n den = true)
    (hi : B.owns (bias p) t) (he : Shape E) : Offers.paid h₀ hp.2 ht E := by
  have cert := h
  simp only [trellised,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨_,hn,hm⟩,hb⟩,hl⟩,_⟩ := cert
  obtain ⟨u,hr,place⟩ := Chart.Series.Block.place hb hi
  obtain ⟨x,y,ax,ay,eqc,eq⟩ := place.applies ht high (3/50)
  rw [Chart.Series.Cell.ratio] at eqc
  have ec : u.C x = bias p := (div_left_inj' (by norm_num : (3/50:ℝ) ≠ 0)).mp eqc
  obtain ⟨part,hj,xc⟩ := Slices.cover hn ax
  obtain ⟨piece,hk,yc⟩ := Slices.cover hm ay
  have seg : Slices.Patch.Within ⟨part,n,piece,den⟩ x y := ⟨hn,hm,xc,yc⟩
  have e := Fixed.Series.stride_ok hl hr
  let b := Slices.Patch.market u.bias part n
  have hc : bias p ∈ Icc (rad b.1) (rad b.2) := by
    rw [← ec]
    exact Slices.Patch.market_ok (b:=u.bias) e.hc hn xc
  obtain ⟨hl,l⟩ := ticket b.1 (Or.inl rfl) hp ht place hr hi.2.1 hi.1 ax ay eq hj hk seg hc h
  obtain ⟨hu,r⟩ := ticket b.2 (Or.inr rfl) hp ht place hr hi.2.1 hi.1 ax ay eq hj hk seg hc h
  apply Offers.paid_of_meets he.1
  apply IsleFinance.bothEnds l r hl hu _ (inner_model h₀ hp.2 ht) he
  exact ⟨div_le_div_of_nonneg_right hc.1 (by norm_num),div_le_div_of_nonneg_right hc.2 (by norm_num)⟩

theorem lift (pass : trellised z B s w depth fuel n den = true) :
    Area.Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  intro p t E hp h ht r k he
  exact paid hp h ht pass ⟨r.1,k,r.2⟩ he

end Chart.First.Inland.Archipelago
end
end N18.Interpolation.LabelLaw.Ball
