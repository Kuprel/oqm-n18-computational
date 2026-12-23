import N18.Radial.ChartLatitudeAdvance
import N18.Radial.ChartLatitudeRun

namespace N18.Radial.Fast.Refine.Latitude.Advance

variable {r : Fin 13 → ℕ} {c n : ℕ}

theorem passed {D : Board (fun i => r i+1) (c+1)} {dy : Cache 13 Word}
    {X : Signed (fun i => r i+1) (c+1)} {H : Cache 13 Word} {depth fuel : Nat}
    {R : Reserve} {M : Market} (h : run (r:=r) (c:=c) D dy X H depth fuel R M = true) :
    ∃ n : Nat, ∃ v : Sheet (n+1),
      runs (r:=r) (c:=c) D dy X H depth v R M = true := by
  simp only [run,Express.clearing_ok,Bool.or_eq_true] at h
  rcases h with e | e <;> exact ⟨_,_,e⟩

end N18.Radial.Fast.Refine.Latitude.Advance

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Queue
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def process (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b _t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Advance.run (r:=L.rows) (c:=L.cols) D (Base.vertical L) X
    (table g b.1) depth fuel R M ||
  Fast.Refine.Latitude.Advance.run (r:=L.rows) (c:=L.cols) D (Base.vertical L) X
    (table g b.1) (depth+2) fuel R M

def test (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.PriceRows.Layout.board L
  let I := First.Anisotropic.input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := process L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.batch D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f

theorem extract {L : Layout} (h : test L B depth fuel = true) (e : Chart.Series.Range u B) :
    ∃ d n : ℕ, ∃ v : Fast.Sheet (n+1),
      Fast.Refine.Latitude.runs (r:=L.rows) (c:=L.cols) (Fast.PriceRows.Layout.board L)
        (Base.vertical L) (First.Anisotropic.sheet L B u) (table (slopes B) u.bias.1)
        d v (allowance (Fast.PriceRows.Layout.board L)) (quote u.bias) = true := by
  let D := Fast.PriceRows.Layout.board L
  let f := process L D (slopes B) (allowance D) depth fuel
  have j := First.Anisotropic.batch_ok L B B.c₀ B.cs B.t₀ B.ts quote f e.2.1 e.2.2.1 h
  rcases u with ⟨φ,b,t⟩
  have he : φ = B.polar := e.1
  subst φ
  unfold f process at j
  rcases Bool.or_eq_true_iff.mp j with j|j
  · exact ⟨depth,Fast.Refine.Latitude.Advance.passed (r:=L.rows) (c:=L.cols) j⟩
  · exact ⟨depth+2,Fast.Refine.Latitude.Advance.passed (r:=L.rows) (c:=L.cols) j⟩

def valid (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    test (First.Anisotropic.grid s w) B depth fuel

theorem ticket {p t : ℝ} (hp : p ∈ Icc (53/100:ℝ) (107/200))
    (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (hc : bias p ∈ Icc (rad B.c₀) (rad B.c₁)) (hy : t ∈ Icc (rad B.t₀) (rad B.t₁))
    (h : valid B s w depth fuel = true) :
    Aligned.Ticket Offers.outerPairs (bias p/(7/100)) (surface wide (7/100) (bias p) t) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,_⟩,hl⟩,hv⟩ := h
  obtain ⟨dep,n,v,hh⟩ := extract hv hr
  let L := First.Anisotropic.grid s w
  let F := Batch.outerEngine.formula B
  let S := Fixed.Series.stride B
  have f : F.Holds u Records.outer (7/100) Offers.outerPairs := Batch.Engine.outer.formula_ok hr
  have e := Fixed.Series.stride_ok hl hr
  have hg := bias_between place e
  have phase : B.polar = true ↔ 99/100 ≤ t := hr.1 ▸ place.1
  let V := Fast.Refine.Latitude.post (Fast.PriceRows.table v)
  refine ⟨L,s,n+1,dep,weight (slopes B) u.bias.1,table (slopes B) u.bias.1,
    North.compute L F S u,V,_,First.Anisotropic.spacing w hs,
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
    (h : valid B s w depth fuel = true)
    (hi : B.owns (bias p) t) (he : Shape E) : Bridge.paid h₀ hp.2 ht E := by
  have hb : B.valid = true := by
    simp only [valid,Bool.and_eq_true] at h
    exact h.1.1.2
  obtain ⟨u,hr,place⟩ := Chart.Series.Block.place hb hi
  exact Bridge.paid_of_meets he.1
    ((ticket hp ht place hr hi.2.1 hi.1 h).apply (outer_model h₀ hp.2 ht) he)

def fastTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := process L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.quick D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def speed (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    fastTest (First.Anisotropic.grid s w) B depth fuel

theorem speed_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    speed B s w depth fuel = valid B s w depth fuel := by
  simp only [speed,valid,fastTest,test,Fast.FixedRows.board_eq,
    Fast.FixedAngle.board_eq,Fast.Refine.Panel.quick_eq,printInput_eq]

theorem lift {B : Chart.Series.Block} {s w d f : ℕ} (pass : valid B s w d f = true) :
    Area.Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  intro p t E hp h ht r k he
  exact paid hp h ht pass ⟨⟨r.1,r.2.le⟩,k,Or.inl r.2⟩ he

end Chart.Latitude.Cover.Queue
end
end N18.Interpolation.LabelLaw.Ball
