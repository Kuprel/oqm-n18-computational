import N18.Radial.ChartFirstInlandTransitBound

namespace N18.Radial.TinyNative.Delta.Quick.Transit
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_q)

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem state_pos (w : Values) : 0 < (state w).d := by
  have h := Hull.common_pos (entry w) Hull.axes
  exact mul_pos (by exact_mod_cast h : 0 < ((Hull.fund w).d : ℤ)) (by decide : 0 < sq)

theorem value_eq (w : Values) (k : Key) (j : Fin 3) :
    (((Hull.fund w).w.get k).get j : ℚ) = (w.get k).get j * (Hull.fund w).d := by
  apply Hull.weights w (i := (k,true,j))
  refine List.mem_flatMap.mpr ⟨k,List.mem_finRange _,?_⟩
  fin_cases j <;> simp [Hull.axesOf]

theorem pair_eq (w : Values) (k : Key) (x y : ℤ) :
    (pair x y ((Hull.fund w).w.get k):ℚ) =
      atPair (rat x) (rat y) (w.get k) * (state w).d := by
  have r := radix_q.ne'
  simp only [pair,atPair,rat,← show radix = Fast.Word.unit by rfl,state,sq]
  push_cast
  simp only [value_eq]
  field_simp

theorem top_eq (w : Values) (k : Key) (x y : ℤ) :
    (Slopes.priceAt x y ((state w).q.get k):ℚ) =
      (Weights.mk (rat x) (rat y)).price (w.get k) * (state w).d := by
  have h : 0 ≤ ((state w).d:ℚ) := by exact_mod_cast (state_pos w).le
  have g : (state w).q.get k = Slopes.coefficients ((Hull.fund w).w.get k) := by
    simp only [state,Slopes.book,get_ofFn]
  rw [g,Slopes.price_eq,price,Weights.price]
  push_cast
  rw [pair_eq,pair_eq,pair_eq,max_right _ _ _ h,max_right _ _ _ h]

theorem bid_eq (w : Values) (b : Block) :
    bid (state w) (Ticks.table w) w b = b.bid w := by
  rw [bid]
  split
  · next a z hz =>
    dsimp only
    split
    · next e =>
      obtain ⟨u,v⟩ := (Bool.and_eq_true ..).mp e
      simp only [pricePair,bound_eq _ _ _ _ _ _ _ _ _ _ (state_pos w)
        (top_eq w a.1 _ _) (top_eq w z.1 _ _),Ticks.exactAt_eq u,Ticks.exactAt_eq v,
        Block.bid,Block.cash,Envelope.upper,hz,List.map_cons,List.map_nil]
    exact Ticks.bid_eq w b
  exact Ticks.bid_eq w b

theorem offer_eq (bs : List Block) (w : Values) : offer bs w = Ticks.offer bs w := by
  simp only [offer,bid_eq,Ticks.offer,Ticks.bid_eq]

theorem arrange_eq (bs : List Block) (w : Values) : arrange bs w = Ticks.arrange bs w := by
  simp only [arrange,offer_eq,Ticks.arrange]

theorem charges_eq (bs : List Block) (w : Values) : charges bs w = Ticks.charges bs w := by
  simp only [charges,offer_eq,Ticks.charges]

end N18.Radial.TinyNative.Delta.Quick.Transit
