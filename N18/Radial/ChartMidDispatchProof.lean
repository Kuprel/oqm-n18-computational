import N18.Radial.ChartMidDispatchScore

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open First.Rules
variable {r : Fin 13 → ℕ} {c n : ℕ}

/-- Directly certify a list of charged levels. There is no requirement
that the schedule maximizing the number of released notes be unique. -/
theorem accepted_levels (vs : Array Level) (xs : List Note) (R : Reserve) (M : Market)
    (h : Complete vs.toList xs) (s : settle (Barter.prepare M) R M vs = true) :
    ∃ V : ByRule.Rule vs.size, Pays V ∧
      score (applied V (Book.empty _) xs) R M = true := by
  have pos : 0 < vs.size := by
    by_contra! e
    exact h.1 (by apply List.eq_nil_of_length_eq_zero; rw [Array.length_toList]; omega)
  have p : ((marks vs).map Prod.fst).Perm xs := by
    rw [unmark]
    exact h.2.2
  obtain ⟨zs,q,u⟩ := reorder _ _ p
  obtain ⟨V,v,r⟩ := exists_rule zs ⟨0,pos⟩
  rw [u] at r
  exact ⟨V,v,by rw [r]; exact settle_score vs h.2.1 zs q R M s⟩

theorem pay_ok (xs : Bids) (R : Reserve) (M : Market) (fuel : ℕ)
    (h : pay (prepare xs) R M fuel = true) :
    ∃ n, ∃ V : ByRule.Rule n, Pays V ∧
      score (applied V (Book.empty _) xs.toList) R M = true :=
  ⟨_,accepted_levels _ _ R M (ticket_ok _ _ _ fuel xs) h⟩

def ValidRule (Z : Test r c) (H : Cache 13 Word) (R : Reserve) (M : Market) :=
  ∃ n, ∃ V : ByRule.Rule n, Pays V ∧ score (Basal.collect Z H V) R M = true

theorem assets_eq (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) :
    let Z : Test r c := ⟨D,X,dy,Word.zero,false,d⟩
    let T := Depot.board (r:=r) (c:=c) D
    (Glen.collect T (Forest.prepare (r:=r) (c:=c) D dy m) Z H).toList.map asset =
      Express.inventory (Posting.collect Z H Express.gather) := by
  intro Z T
  have a := Forest.collect_eq T Z H m hd
  have e : (Vault.collect T Z H).toList = (Signal.collect T Z H).reverse := by
    rw [← Vault.collect_eq,Vault.listed,List.reverse_reverse]
  have u (xs : List Note) : xs.map asset = Counter.decode (Till.decode xs) := by
    simp [asset,Counter.decode,Till.decode,Function.comp_def]
  have z := Depot.collect_eq Z H rfl
  rw [u,Glen.collect_eq,a,e,Signal.collect_eq,Till.restore,Tableau.collect_eq,Counter.restore,
      z,Timber.collect_eq,Porch.collect_eq,Terrace.collect_eq]
  simp only [Roll.capture,List.reverse_reverse]

theorem rebuild (Z : Test r c) (H : Cache 13 Word) (V : ByRule.Rule n) (xs : List Note)
    (h : xs.map asset = Express.inventory (Posting.collect Z H Express.gather)) :
    applied V (Book.empty _) xs = Basal.collect Z H V := by
  have e := Express.rebuild_collect V Z H
  rw [Express.rebuild,← h,List.foldl_map] at e
  rw [← Posting.collect_eq]
  exact e

theorem certified (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) (R : Reserve) (M : Market) (fuel : ℕ)
    (h : pay (prepare (Glen.collect (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy m) ⟨D,X,dy,Word.zero,false,d⟩ H)) R M fuel = true) :
    ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,d⟩ H R M := by
  obtain ⟨n,V,p,t⟩ := pay_ok _ _ _ _ h
  exact ⟨n,V,p,by rw [← rebuild _ _ V _ (assets_eq (r:=r) (c:=c) D dy X H d m hd)]; exact t⟩

end N18.Radial.Fast.Refine.Latitude.Dispatch
