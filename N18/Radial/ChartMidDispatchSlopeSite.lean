import N18.Radial.ChartMidDispatchSlopeDebit

namespace N18.Radial.Fast.Refine.Latitude.LocalSplit

open Till (Note Bids Panel line branch row square)
open N18.Interpolation.LabelLaw.Ball.Chart
open Signal (neg)
open Dispatch (applied)
open Streaming (sort)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Fin 13 → ℕ} {c n : ℕ}

def site (T : Depot.Roots r c) (Z : Test r c) (x : Cell r c) :=
  square x.2.1.1 (row T Z.signed x.2.1.1) x.2.1.2 x.2.2 x.1

theorem site_eq (Z : Test r c) (x : Cell r c) (e : Z.gamma = Word.zero) :
    view (site (Depot.board (r:=r) (c:=c) Z.board) Z x) = Basal.quad Z x := by
  rcases x with ⟨g,⟨i,j⟩,k⟩
  simp only [site,view,Till.square_eq,Plain.square_eq,Plain.row_eq,Depot.row_eq Z e,
    Porch.square_eq,Plain.raw_eq,Porch.view_panel]

def enter (z : ℤ) (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word)
    (V : ByRule.Rule n) (B : Book n) (x : Cell r c) :=
  let W := Z.spacing x
  debit V z Z.depth W (Test.guarantee H x W) (site T Z x) B

def account (z : ℤ) (Z : Test r c) (H : Cache 13 Word) (V : ByRule.Rule n) :=
  walk (enter z (Depot.board (r:=r) (c:=c) Z.board) Z H V) (Book.empty n)

theorem record (z : ℤ) (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word)
    (V : ByRule.Rule n) :
    applied V (Book.empty _) (details z T Z H).toList =
      walk (enter z T Z H V) (Book.empty n) := by
  let f (xs : Bids) := applied V (Book.empty n) xs.toList
  unfold details walk
  change f _ = Fin.foldl 13 _ (f #[])
  apply fold_through
  intro B i
  apply fold_through
  intro C j
  apply fold_through
  intro D k
  simp only [allFour,f,debit_eq,enter,site,Posting.ground,ShortProduct.Bolt.mul_eq,
    ShortProduct.mul_eq]
  rfl

end N18.Radial.Fast.Refine.Latitude.LocalSplit
