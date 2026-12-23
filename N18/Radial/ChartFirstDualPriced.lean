import N18.Radial.ChartFirstDualPrices

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Ranked Finset Pay Fixed Bank Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Dual

variable {n s l q γ : ℕ} {η : ℚ} {A : ArrayK} {r : ℝ} {ps : List Patch}
    {F : Field} {E : Set Table}

def verify (B : Book n) (R : Reserve) (M : Fast.Market) (q : ℕ) (f : ℤ → Bool) :=
  let V := Cap.prices B R M weights q
  V.passes V && f (B.due V)

set_option maxHeartbeats 400000 in
theorem priced (B : Book n) (hs : 0 < s) (h : Pay.Matrix A r ps)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hg : verify B (allowance (Fast.board (design s))) (Fast.formMarket A) q (fits s l γ η) = true)
    (ha : MeasurableSet E) (hw : NorthSize.q (northTag ⁻¹' E) ∈ Icc (rad l) (rad q))
    (hz : Step (Book.empty n) B (selected (design s) E)
      (∫ x in E, net (design s) F (rad γ) x ∂tableLaw)) :
    deficit ps r F E ≤ -(η:ℝ) := by
  have hb : rad q + mass (Pay.extra (design s)) ≤ mass (funds (design s) q) := by
    rw [funds,mass_add]
    exact add_le_add (quantize_ok q) le_rfl
  rw [verify,Bool.and_eq_true] at hg
  have nn (b : Bool) (k : Fin n) (i : Axis) : 0 ≤ multiplier (design s) B A q b k i :=
    multiplier_nn (A i) (cumulative B.table.atKey b k) (funds (design s) q)
  let V := prices (design s) B A q
  have hv : ∀ k i, 0 ≤ values V k i := prices_nn (V:=V) hg.1
  have hf := fits_ok (s:=s) (l:=l) (γ:=γ) (η:=η) (z:=B.due V) hg.2
  refine receipt (a:=multiplier (design s) B A q) (V:=values V)
    (D:=ledger B) (β:=mass (funds (design s) q)) h (spacing hs) ha ?_ hr hp hi hu
    (show 0 ≤ rad γ by unfold rad; positivity)
    hf hb nn (prices_ok (design s) B A q) (hz.finish _ hv)
  rwa [sub_add_cancel]

theorem score_ok {rows : Fin 13 → ℕ} {k : ℕ} (D : Fast.Board (fun i => rows i+1) (k+1))
    (U : Reserve) (dy : Fast.Cache 13 Fast.Word) (M : Fast.Market)
    (S : Signed (fun i => rows i+1) (k+1)) (pay : ByRule.Rule n)
    (extra : Bool) (depth q : ℕ) (γ : Fast.Word) (f : ℤ → Bool) :
    Cap.score D U dy M weights S pay extra depth q γ f =
      verify (ByRule.collect (r:=rows) (k:=k) ⟨D,S,dy,γ,extra,depth⟩ pay) U M q f := by
  simp only [Cap.score,verify,Book.due,dense_cost,predict_cost]

def test (X : Base.Data (design s)) (pay : ByRule.Rule n) (A : ArrayK)
    (extra : Bool) (depth l q γ : ℕ) (η : ℚ) :=
  let L := design s
  let D := Fast.board L
  Cap.score (r:=L.rows) (k:=L.cols) D (allowance D) (Base.vertical L)
    (Fast.formMarket A) weights X pay extra depth q (Fast.Word.encode (Pay.ratio γ)) (fits s l γ η)

theorem test_ok {X : Base.Data (design s)} {pay : ByRule.Rule n}
    (good : Rules.Pays pay) {extra : Bool} {depth : ℕ}
    (hs : 0 < s) (h : Pay.Matrix A r ps)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hl : Base.Lower (design s) (Base.read (design s) X) F)
    (hg : test X pay A extra depth l q γ η = true)
    (ha : MeasurableSet E) (hw : NorthSize.q (northTag ⁻¹' E) ∈ Icc (rad l) (rad q)) :
    deficit ps r F E ≤ -(η:ℝ) := by
  erw [test,score_ok (rows:=(design s).rows) (k:=(design s).cols)] at hg
  exact priced _ hs h hr hp hi hu hg ha hw (Rules.charged _ X _ _ _ good hl hi E)

end Dual

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
