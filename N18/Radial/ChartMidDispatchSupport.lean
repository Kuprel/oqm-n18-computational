import N18.Radial.ChartMidDispatchWeights

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Dispatch (portion)
variable {n : ℕ}

theorem nonneg {x y : ℤ} (h : 0 ≤ x) (k : 0 ≤ y) : 0 ≤ prodUp x y := by
  have w := mul_nonneg h k
  change 0 ≤ -((-(x*y))/2199023255552)
  omega

theorem positive {x y : ℤ} (h : 0 < x) (k : 0 < y) : 0 < prodUp x y := by
  have w := mul_pos h k
  change 0 < -((-(x*y))/2199023255552)
  omega

theorem bounds {e : Note} (h : Lower e) (a : Axis) :
    0 ≤ Dispatch.unit e a ∧
    (a.1 = (weights e).first → prodUp e.amount ((weights e).low a.2) ≤ Dispatch.unit e a) ∧
    (a.1 = (weights e).second → prodUp e.amount ((weights e).high a.2) ≤ Dispatch.unit e a) := by
  obtain ⟨q,r,s⟩ := stocked h.1
  have v := nonneg q.le (r a.2)
  have w := nonneg q.le (s a.2)
  change 0 ≤ portion (weights e) a ∧
    (a.1 = (weights e).first → _ ≤ portion (weights e) a) ∧
    (a.1 = (weights e).second → _ ≤ portion (weights e) a)
  rw [portion,show (weights e).weight = e.amount by rfl]
  split_ifs <;> constructor <;> omega

theorem sum_nonneg {zs : List Note} (h : ∀ x ∈ zs, Lower x) (a : Axis) :
    0 ≤ Dispatch.total zs a := by
  induction zs with
  | nil => exact le_refl _
  | cons e zs ih =>
    rw [Dispatch.total,List.map_cons,List.sum_cons]
    exact add_nonneg (bounds (h e List.mem_cons_self) a).1
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem entry_bound {zs : List Note} (h : ∀ x ∈ zs, Lower x) {e : Note} (he : e ∈ zs)
    (a : Axis) : Dispatch.unit e a ≤ Dispatch.total zs a := by
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem he
  have a₀ := sum_nonneg (zs:=xs) (fun t ht => h t (List.mem_append.mpr (.inl ht))) a
  have a₁ := sum_nonneg (zs:=ys)
    (fun t ht => h t (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ ht)))) a
  rw [Dispatch.total_append]
  change _ ≤ _ + (Dispatch.unit e a + Dispatch.total ys a)
  omega

theorem lower_paid {zs : List Note} (h : ∀ x ∈ zs, Lower x) (V : Sheet n) (k : Fin n)
    (mask : ∀ a, Dispatch.total zs a = 0 ∨ V.atKey k a = 0) {e : Note} (he : e ∈ zs) :
    Till.paid (PriceRows.table V) (e,k) = true := by
  have l := h e he
  obtain ⟨q,r,s⟩ := stocked l.1
  have a (i : Slot) : (weights e).low i * V.atKey k ((weights e).first,i) = 0 := by
    rcases (r i).eq_or_lt with u|u
    · rw [← u,zero_mul]
    have w := (positive q u).trans_le
      (((bounds l ((weights e).first,i)).2.1 rfl).trans (entry_bound h he _))
    rw [(mask _).resolve_left (ne_of_gt w),mul_zero]
  have b (i : Slot) : (weights e).high i * V.atKey k ((weights e).second,i) = 0 := by
    rcases (s i).eq_or_lt with u|u
    · rw [← u,zero_mul]
    have w := (positive q u).trans_le
      (((bounds l ((weights e).second,i)).2.2 rfl).trans (entry_bound h he _))
    rw [(mask _).resolve_left (ne_of_gt w),mul_zero]
  rw [paid_iff _ _ _ l.1,l.2]
  simp only [Weights.price,Weights.dot,fold6,a,b,add_zero]
  exact le_refl _

theorem upper_paid (P : Sheet 1) (V : Sheet n) (k : Fin n)
    (h : ∀ i, V.atKey k i ≤ P.atKey 0 i) {e : Note} (he : Upper (PriceRows.table P) e) :
    Till.paid (PriceRows.table V) (e,k) = true :=
  (paid_iff _ _ _ he.1).mpr ((price_mono he.1 P V k h).trans ((less_iff _ _ _).mp he.2))

end N18.Radial.Fast.Refine.Latitude.Streaming
