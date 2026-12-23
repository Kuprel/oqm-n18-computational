import N18.Radial.ChartMidDispatchStreamMass

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n : ℕ}

def weights (e : Note) := (Dispatch.asset e).w

theorem row_nonneg (f : Slot → ℤ) (h : (PriceRows.row f).valid = true) :
    ∀ i, 0 ≤ f i := by
  simp only [PriceRows.row,PriceRows.pack,PriceRows.allowed,PackedCost.fits,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b,c⟩,d,e,g⟩ := h
  rintro ⟨s,j⟩
  cases s <;> fin_cases j
  · exact d.1
  · exact e.1
  · exact g.1
  · exact a.1
  · exact b.1
  · exact c.1

theorem stocked {e : Note} (h : e.stocked = true) :
    0 < e.amount ∧ (∀ i, 0 ≤ (weights e).low i) ∧ (∀ i, 0 ≤ (weights e).high i) := by
  rw [e.hs] at h
  simp only [Bool.and_eq_true,PackedCost.fits,decide_eq_true_eq] at h
  have a : e.a = PriceRows.row (weights e).low := e.view.ha
  have b : e.b = PriceRows.row (weights e).high := e.view.hb
  exact ⟨by omega,row_nonneg _ (a ▸ h.2.1.1),row_nonneg _ (b ▸ h.2.1.2)⟩

theorem less_iff (P : Sheet n) (e : Note) (k : Fin n) :
    Till.less (PriceRows.table P) e k = true ↔ (weights e).price P k ≤ e.value := by
  rw [Till.less_eq,Counter.less_eq]
  change Bracket.less (PriceRows.table P) (weights e) e.view.a e.view.b k e.value = true ↔ _
  have a : e.view.a = PriceRows.row (weights e).low := e.view.ha
  have b : e.view.b = PriceRows.row (weights e).high := e.view.hb
  rw [a,b,Bracket.less_ok,Tender.value_eq,PriceRows.quote_eq,PackedCost.price_eq,decide_eq_true_eq]

theorem paid_iff (P : Sheet n) (e : Note) (k : Fin n) (h : e.stocked = true) :
    Till.paid (PriceRows.table P) (e,k) = true ↔ (weights e).price P k ≤ e.value := by
  have u := (stocked h).1
  simp only [Till.paid,ne_of_gt u,u,↓reduceIte,less_iff]

theorem six_mono (f g : Slot → ℤ) (h : ∀ i, f i ≤ g i) : fold6 f ≤ fold6 g :=
  add_le_add (add_le_add (h _) (add_le_add (h _) (h _)))
    (add_le_add (h _) (add_le_add (h _) (h _)))

theorem price_mono {e : Note} (he : e.stocked = true) (P : Sheet 1) (V : Sheet n) (k : Fin n)
    (h : ∀ i, V.atKey k i ≤ P.atKey 0 i) :
    (weights e).price V k ≤ (weights e).price P 0 := by
  let w := weights e
  obtain ⟨_,a,b⟩ := stocked he
  have l := six_mono _ _ (fun i => mul_le_mul_of_nonneg_left (h (w.first,i)) (a i))
  have r := six_mono _ _ (fun i => mul_le_mul_of_nonneg_left (h (w.second,i)) (b i))
  have s := add_le_add l r
  dsimp only [w] at s
  change -((-_)/2199023255552) ≤ -((-_)/2199023255552)
  omega

end N18.Radial.Fast.Refine.Latitude.Streaming
