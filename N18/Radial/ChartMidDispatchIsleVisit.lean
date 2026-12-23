import N18.Radial.ChartMidDispatchIsleOrder

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open LocalSplit (site)
variable {r : Fin 13 → ℕ} {c n : ℕ} {α β : Type}

def visit (f : α → Cell r c → α) (s : α) :=
  Fin.foldl 13 (fun u i =>
    Fin.foldl (r i) (fun v j =>
      Fin.foldl c (fun w k =>
        allFour (fun z g => f z (g,⟨i,j⟩,k)) w) v) u) s

theorem relate (p : α → β → Prop) (f : α → Fin n → α) (g : β → Fin n → β)
    (a : α) (b : β) (h : p a b)
    (u : ∀ A B i, p A B → p (f A i) (g B i)) :
    p (Fin.foldl n f a) (Fin.foldl n g b) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    rw [Fin.foldl_succ,Fin.foldl_succ]
    exact ih _ _ _ _ (u _ _ _ h) (fun A B i => u _ _ _)

theorem visit_rel (p : α → β → Prop) (f : α → Cell r c → α) (g : β → Cell r c → β)
    (a : α) (b : β) (h : p a b)
    (u : ∀ A B x, p A B → p (f A x) (g B x)) :
    p (visit f a) (visit g b) := by
  unfold visit
  refine relate _ _ _ _ _ h (fun A B i t => ?_)
  refine relate _ _ _ _ _ t (fun C D j v => ?_)
  refine relate _ _ _ _ _ v (fun E F k w => ?_)
  exact u _ _ _ (u _ _ _ (u _ _ _ (u _ _ _ w)))

def lot (R : Reach.Rules) (T : Depot.Roots r c) (Z : Test r c)
    (Y : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (x : Cell r c) : Lot :=
  let W := Z.spacing x
  let u := R.atPair x.1
  ⟨W,Test.guarantee H x W,⟨u.z,min u.depth Z.depth⟩,
   site T Z x,site T {Z with signed := Y} x⟩

def arrange (P : PriceRows.Table 1) (m : ℕ) (v : Cell r c → Lot) :=
  visit (fun A x => District.enter P m A (v x)) start

def ordered (P : PriceRows.Table 1) (m k den : ℕ) (v : Cell r c → Lot) :=
  visit (fun A x => revise P m k den A (v x)) #[]

theorem sorted (P : PriceRows.Table 1) (m k den : ℕ) (v : Cell r c → Lot) :
    Consistent m k den (arrange P m v) (ordered P m k den v) := by
  exact visit_rel (Consistent m k den) _ _ _ _ (List.Perm.refl [])
    (fun A B x h => consistent P m k den A B (v x) h)

end N18.Radial.Fast.Refine.Latitude.Isle
