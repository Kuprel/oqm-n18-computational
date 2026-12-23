import N18.Radial.ChartMidBracketProof

namespace N18.Radial.Fast.Refine.Latitude.Bracket

variable {n : ℕ}

set_option maxRecDepth 4096 in
theorem dot_ok (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ)
    (h : (PriceRows.row v).valid = true)
    (g : (((PriceRows.table P).blocks.get k).get j).valid = true) :
    Good (dot (PriceRows.row v) (((PriceRows.table P).blocks.get k).get j))
      6 (Dense.six P k j v) := by
  simp only [PriceRows.row,PriceRows.pack,PriceRows.allowed,Bool.and_eq_true] at h
  simp only [PriceRows.table,Fast.cache_ok,PriceRows.pack,PriceRows.allowed,Bool.and_eq_true] at g
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := h
  obtain ⟨⟨u,w,r⟩,s,t,z⟩ := g
  simp only [PriceRows.table,Fast.cache_ok,PriceRows.row,PriceRows.pack,dot,Dense.six]
  have eq := join (join (unit_bounds _ _ a u)
      (join (unit_bounds _ _ b w) (unit_bounds _ _ c r) (by decide)) (by decide))
    (join (unit_bounds _ _ d s)
      (join (unit_bounds _ _ e t) (unit_bounds _ _ f z) (by decide)) (by decide)) (by decide)
  exact eq

theorem less_ok (P : Sheet n) (w : Weights) (k : Fin n) (m : ℤ) :
    less (PriceRows.table P) w (PriceRows.row w.low) (PriceRows.row w.high) k m =
      decide (Tender.value (PriceRows.table P) w (PriceRows.row w.low)
        (PriceRows.row w.high) k ≤ m) := by
  rw [less]
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a,b⟩,x⟩,y⟩,q⟩ := h
    have e := join (dot_ok P k _ _ a x) (dot_ok P k _ _ b y) (by decide)
    simp only [Tender.value_eq,PriceRows.quote_eq,PackedCost.price_eq]
    exact test_exact e q
  · rfl

end N18.Radial.Fast.Refine.Latitude.Bracket
