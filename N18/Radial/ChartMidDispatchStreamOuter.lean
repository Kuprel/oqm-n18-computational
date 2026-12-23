import N18.Radial.ChartMidDispatchStreaming

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split.Streaming
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def submit (B : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (F : Fast.Refine.Latitude.Forest.Trees L.rows)
    (coarse : Fast.Sheet 1) (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b t : Pair) (X : Base.Data L) :=
  let q := Fast.Refine.Latitude.Streaming.starter coarse R M
  let A := Fast.Refine.Latitude.Streaming.plan D T F (Base.vertical L) X (table g b.1) depth q
  Fast.Refine.Latitude.Streaming.payPlan A R M fuel ||
    ReserveDepth.sealedPay (refineCell B b t) 9460 12600 8 fuel

def rapidTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := submit B L D T F (Fast.Refine.Latitude.Streaming.rough T F) (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.trellis D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def rapid (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    rapidTest (First.Anisotropic.grid s w) B depth fuel

theorem extract {L : Layout} (h : rapidTest L B depth fuel = true) (e : Chart.Series.Range u B) :
    backup B u.bias u.tilt fuel = true ∨
    ∃ d, Fast.Refine.Latitude.Dispatch.ValidRule (r:=L.rows) (c:=L.cols)
      ⟨Fast.PriceRows.Layout.board L,First.Anisotropic.sheet L B u,
        Base.vertical L,Fast.Word.zero,false,d⟩ (table (slopes B) u.bias.1)
        (allowance (Fast.PriceRows.Layout.board L)) (quote u.bias) := by
  let D := Fast.PriceRows.Layout.board L
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := submit B L D T F (Fast.Refine.Latitude.Streaming.rough T F) (slopes B) (allowance D) depth fuel
  have heq : Fast.Refine.Panel.joint (P:=Fast.Market) D (printInput L B) =
      Fast.Refine.Panel.quick D (printInput L B) := by
    simp only [printInput,Fast.Refine.Panel.joint_branch]
  simp only [rapidTest,Fast.Refine.Panel.trellis_eq,Fast.Refine.Panel.orchard_eq,
    Fast.FixedRows.board_eq,Fast.FixedAngle.board_eq] at h
  rw [heq] at h
  simp only [Fast.Refine.Panel.quick_eq,printInput_eq] at h
  have j := First.Anisotropic.batch_ok L B B.c₀ B.cs B.t₀ B.ts quote f e.2.1 e.2.2.1 h
  rcases u with ⟨φ,b,t⟩
  have he : φ = B.polar := e.1
  subst φ
  unfold f submit at j
  rcases Bool.or_eq_true_iff.mp j with j|j
  · exact Or.inr (Fast.Refine.Latitude.Streaming.plan_ok (r:=L.rows) (c:=L.cols)
      D (Base.vertical L) _ _ depth _ _ fuel _ j)
  · left
    simpa only [backup,ReserveDepth.sealedPay_eq] using j

theorem ticket {p t : ℝ} (hp : p ∈ Icc (53/100:ℝ) (107/200))
    (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (hc : bias p ∈ Icc (rad B.c₀) (rad B.c₁)) (hy : t ∈ Icc (rad B.t₀) (rad B.t₁))
    (h : rapid B s w depth fuel = true) :
    Aligned.Ticket Offers.outerPairs (bias p/(7/100)) (surface wide (7/100) (bias p) t) := by
  simp only [rapid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,_⟩,hl⟩,hv⟩ := h
  rcases extract hv hr with back | ⟨dep,n,V,v,hh⟩
  · exact recover hp ht place hr hl back
  let L := First.Anisotropic.grid s w
  let F := Batch.outerEngine.formula B
  let S := Fixed.Series.stride B
  have f : F.Holds u Records.outer (7/100) Offers.outerPairs := Batch.Engine.outer.formula_ok hr
  have e := Fixed.Series.stride_ok hl hr
  have hg := bias_between place e
  have phase : B.polar = true ↔ 99/100 ≤ t := hr.1 ▸ place.1
  refine ⟨L,s,n,dep,weight (slopes B) u.bias.1,table (slopes B) u.bias.1,
    North.compute L F S u,V,_,First.Anisotropic.spacing w hs,
    Tiny.sparse_ok (outerRates_ok hg) Tiny.source_outer,?_,
    ground (C:=(B.c₀,B.c₁)) (T:=(B.t₀,B.t₁)) hp ht phase hc hy hg.1,
    weight_nn _ _,weight_ok _ _,v,?_⟩
  · obtain ⟨x,y,ax,ay,_,eq⟩ := place.applies ht wide (((7/100 : ℚ)) : ℝ)
    norm_num at eq
    rw [North.compute_ok,← eq]
    have j := box_lower (L:=L) wide_match (by norm_num) f e ax ay
    norm_num at j
    exact j
  · simp only [First.Anisotropic.sheet_eq,
      Fast.PriceRows.Layout.board_eq,Fast.fresh_ok] at hh
    unfold Aligned.verify Base.prepare
    exact score_ok hh s

theorem paid {p t : ℝ} {E : Set Frame} (h₀ : 1/2 ≤ p)
    (hp : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (h : rapid B s w depth fuel = true)
    (hi : B.owns (bias p) t) (he : Shape E) : Bridge.paid h₀ hp.2 ht E := by
  have hb : B.valid = true := by
    simp only [rapid,Bool.and_eq_true] at h
    exact h.1.1.2
  obtain ⟨u,hr,place⟩ := Chart.Series.Block.place hb hi
  exact Bridge.paid_of_meets he.1
    ((ticket hp ht place hr hi.2.1 hi.1 h).apply (outer_model h₀ hp.2 ht) he)

theorem lift {B : Chart.Series.Block} {s w d f : ℕ} (pass : rapid B s w d f = true) :
    Area.Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  intro p t E hp h ht r k he
  exact paid hp h ht pass ⟨⟨r.1,r.2.le⟩,k,Or.inl r.2⟩ he

end Chart.Latitude.Cover.Split.Streaming
end
end N18.Interpolation.LabelLaw.Ball
