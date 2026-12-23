import N18.Radial.ChartLatitudeGlen

namespace N18.Radial.Fast.Refine.Latitude.Purse

variable {r : Fin 13 → ℕ} {c n : ℕ}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A sheet proposed for a different point can be used after checking it against
the current market and the full list of charges for the current rectangle. -/
theorem checked (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) (v : Sheet (n+1)) (R : Reserve) (M : Market) :
    settle (Barter.prepare M)
      (Glen.collect (Depot.board (r:=r) (c:=c) D) (Forest.prepare (r:=r) (c:=c) D dy m)
        ⟨D,X,dy,Word.zero,false,d⟩ H) v R M =
      runs (r:=r) (c:=c) D dy X H d v R M := by
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,d⟩
  let T := Depot.board (r:=r) (c:=c) D
  have a := Forest.collect_eq T Z H m hd
  have e : (Vault.collect T Z H).toList = (Signal.collect T Z H).reverse := by
    rw [← Vault.collect_eq,Vault.listed,List.reverse_reverse]
  have u : ∀ xs, settle (Barter.prepare M) xs v R M = Vault.settle xs v R M := by
    intro xs
    simp only [settle,Vault.settle,Barter.actual_eq]
  have z := Depot.collect_eq Z H rfl
  rw [u,Glen.collect_eq,a,Vault.settle_eq,e,Signal.collect_eq,Till.settle_eq,Till.restore,
      Tableau.collect_eq,Counter.settle_eq,Counter.restore,z,Timber.collect_eq,
      Porch.collect_eq,Terrace.collect_eq]
  simp only [Roll.capture,List.reverse_reverse,Bracket.settle_eq,Tender.settle_eq,Chunks.settle_eq]
  exact Express.clearing_ok Z H v R M

end N18.Radial.Fast.Refine.Latitude.Purse
