import N18.Radial.ChartLatitudeRun

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Graded
open Mesh North Chart.Lattice Chart.Series First Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}
  {ks : List ℕ}

def size (ks : List ℕ) (s : ℕ) (i : Fin 13) := min s (max 1 (ks[i.val]?.getD s))

def layout (ks : List ℕ) (s w : ℕ) : Layout where
  rows i := (design (size ks s i)).rows i
  cols := (design w).cols
  rp i := (design (size ks s i)).rp i
  cp := (design w).cp

theorem spaced (ks : List ℕ) (w : ℕ) (hs : 0 < s) (i : Fin 13) :
    (layout ks s w).dy i ≤ rad s := by
  have e : 0 < size ks s i := lt_min hs (lt_of_lt_of_le (by decide) (le_max_left 1 _))
  exact (First.spacing e i).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (min_le_left s _)) (by norm_num))

def valid (ks : List ℕ) (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    Run.test (layout ks s w) B depth fuel

theorem ticket {p t : ℝ} (hp : p ∈ Icc (53/100:ℝ) (107/200))
    (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (hc : bias p ∈ Icc (rad B.c₀) (rad B.c₁)) (hy : t ∈ Icc (rad B.t₀) (rad B.t₁))
    (h : valid ks B s w depth fuel = true) :
    Aligned.Ticket Offers.outerPairs (bias p/(7/100)) (surface wide (7/100) (bias p) t) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,_⟩,hl⟩,hv⟩ := h
  obtain ⟨n,v,hh⟩ := Run.extract hv hr
  let L := layout ks s w
  let F := Batch.outerEngine.formula B
  let S := Fixed.Series.stride B
  have f : F.Holds u Records.outer (7/100) Offers.outerPairs := Batch.Engine.outer.formula_ok hr
  have e := Fixed.Series.stride_ok hl hr
  have hg := bias_between place e
  have phase : B.polar = true ↔ 99/100 ≤ t := hr.1 ▸ place.1
  let V := Fast.Refine.Latitude.post (Fast.PriceRows.table v)
  refine ⟨L,s,n+1,depth,weight (slopes B) u.bias.1,table (slopes B) u.bias.1,
    North.compute L F S u,V,_,spaced ks w hs,
    Tiny.sparse_ok (outerRates_ok hg) Tiny.source_outer,?_,
    ground (C:=(B.c₀,B.c₁)) (T:=(B.t₀,B.t₁)) hp ht phase hc hy hg.1,
    weight_nn _ _,weight_ok _ _,post_pays _,?_⟩
  · obtain ⟨x,y,ax,ay,_,eq⟩ := place.applies ht wide (((7/100 : ℚ)) : ℝ)
    norm_num at eq
    rw [North.compute_ok,← eq]
    have j := box_lower (L:=L) wide_match (by norm_num) f e ax ay
    norm_num at j
    exact j
  · simp only [Fast.Refine.Latitude.runs,First.Anisotropic.sheet_eq,
      Fast.PriceRows.Layout.board_eq,Fast.fresh_ok] at hh
    unfold Aligned.verify Base.prepare
    exact score_ok hh s

theorem paid {p t : ℝ} {E : Set Frame} (h₀ : 1/2 ≤ p)
    (hp : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (h : valid ks B s w depth fuel = true)
    (hi : B.owns (bias p) t) (he : Shape E) : Bridge.paid h₀ hp.2 ht E := by
  have hb : B.valid = true := by
    simp only [valid,Bool.and_eq_true] at h
    exact h.1.1.2
  obtain ⟨u,hr,place⟩ := Chart.Series.Block.place hb hi
  exact Bridge.paid_of_meets he.1
    ((ticket hp ht place hr hi.2.1 hi.1 h).apply (outer_model h₀ hp.2 ht) he)

def speed (ks : List ℕ) (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    Run.fastTest (layout ks s w) B depth fuel

theorem speed_eq (ks : List ℕ) (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    speed ks B s w depth fuel = valid ks B s w depth fuel := by
  simp only [speed,valid,Run.fastTest,Run.test,Fast.FixedRows.board_eq,
    Fast.FixedAngle.board_eq,Fast.Refine.Panel.quick_eq,printInput_eq]

theorem lift {B : Chart.Series.Block} {s w d f : ℕ} (pass : valid ks B s w d f = true) :
    Area.Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  intro p t E hp h ht r k he
  exact paid hp h ht pass ⟨⟨r.1,r.2.le⟩,k,Or.inl r.2⟩ he


end Chart.Latitude.Cover.Graded
end
end N18.Interpolation.LabelLaw.Ball
