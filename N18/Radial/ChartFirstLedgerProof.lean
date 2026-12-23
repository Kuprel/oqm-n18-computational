import N18.Radial.ChartFirstLedger
import N18.Radial.ChartFirstRapidGroup

namespace N18.Radial.Fast.ShortProduct.Ledger

theorem matrix_eq (f : Matrix) : matrix f = f := by
  simp only [matrix,save4_ok]

theorem prepare_eq (U : RowFrame) : prepare U = U := by
  simp only [prepare,buffer,matrix_eq]
  rfl

theorem prepaid_eq (R : Row) (g : Pair) (y : Word) :
    at4 (prepaid R) g =
      (((R.sw.rates g).val (R.L.anchor y)).a,(R.sw.rates g).bound (R.L.anchor y) R.W) := by
  simp only [prepaid,save4_ok,matrix_eq,Rates.bound,Rates.atAnchor,Rates.val,
    Rates.dz,Rates.dc,Anchor.dz,Anchor.ddz,Anchor.wide,Line.anchor]

private theorem nonneg (E : Enclosure) (i j : Pair) : 0 ≤ E.upper i j := by
  unfold Enclosure.upper
  split
  · exact le_max_left _ _
  · exact le_max_left _ _

private theorem sum_positive {f : Pair → ℤ} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum4 f :=
  add_nonneg (add_nonneg (add_nonneg (h _) (h _)) (h _)) (h _)

theorem floor_eq (E : Enclosure) {d δ : ℤ} (h : d ≤ δ) : E.bottom d δ = δ := by
  have a : 0 ≤ E.fine := by
    have u : 0 ≤ sum4 (fun i => E.upper i i) := sum_positive (fun i => nonneg E i i)
    unfold Enclosure.fine up
    omega
  have b : 0 ≤ E.coarse := by
    have u : 0 ≤ sum4 (fun i => sum4 (E.upper i)) :=
      sum_positive (fun i => sum_positive (nonneg E i))
    unfold Enclosure.coarse up
    omega
  unfold Enclosure.bottom
  apply max_eq_left
  split <;> omega

theorem charge_eq (x : Bool → Corners) (s top : Bool) (R : Rates) (A : Anchor) (W : Sizes) (δ : ℤ) :
    charge x s top ((R.val A).a,R.bound A W) δ = Corners.charge x s top R A W δ := by
  cases top
  · simp only [charge,Corners.charge,Bool.not_false,Bool.true_and,decide_eq_true_eq,
      Bool.false_eq_true,if_false]
    split
    · rename_i h
      exact (floor_eq _ h).symm
    · rfl
  · rfl

theorem shape_eq (F : Frame) (y p x : Word) : shape F y p x = refresh F y p x := by
  simp only [shape,refresh,curve_eq,precalc_ok]

theorem prod_eq (x y : Word) : prod x y = x.prod y := by
  simp only [prod,Bolt.mul_eq,mul_eq,Word.prod]
  split <;> rfl

theorem grad_eq (G : Geometry) (B : Triple Partials) (P : Partials) :
    grad G B P = G.grad B P := by
  funext i
  simp only [grad,rate,Geometry.grad,Geometry.movement,Geometry.rate,Word.sumB_eq,prod_eq]

theorem hess_eq (G : Geometry) (B : Triple Partials) (P : Partials) :
    hess G B P = G.hess B P := by
  funext i j
  simp only [hess,rate,slope,extra,Geometry.hess,Geometry.rate,Geometry.slope,
    Geometry.extra,Word.sumB_eq,prod_eq]

theorem enclose_eq (F : Frame) (y p x : Word) (d : Sparse.Motion) (l : Lookup) (q : Edges.Request) :
    enclose (refresh F y p x) d l q = Fused.enclose F y p x d l q := by
  funext t s
  simp only [enclose,Fused.enclose,grad_eq,hess_eq]
  rfl

theorem column_eq : column = Fused.column := by
  funext F flag A r y p
  simp only [column,Fused.column,shape_eq,enclose_eq]

theorem entries_eq : entries = Fused.entries := by
  funext U J K y ny
  simp only [entries,Fused.entries,column_eq]

theorem totals_eq (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :
    totals U J K (prepaid U.R) y ny = Fused.totals U J K y ny := by
  simp only [totals,Fused.totals,entries_eq,fun g => prepaid_eq U.R g y,charge_eq]

theorem fields_eq {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input)
    (b t : Word) (top : Bool) (J : Edges.Store) :
    fields D I b t top J = Edges.prices D I b t top J := by
  have v : fields D I b t top J = Fused.fields D I b t top J := by
    simp only [fields,Fused.fields,prepare_eq,totals_eq]
  rw [v,Fused.fields_eq,Sparse.fields_eq,Target.fields_eq,ShortProduct.fields_eq,Limb.prices_eq]

end N18.Radial.Fast.ShortProduct.Ledger
