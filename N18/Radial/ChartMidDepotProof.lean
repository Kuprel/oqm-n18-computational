import N18.Radial.ChartMidDepot
import N18.Radial.ChartMidAuctionProof

namespace N18.Radial.Fast.Refine.Latitude.Depot

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem row_eq (Z : Test r c) (h : Z.gamma = Word.zero) (i : Fin 13) :
    row (board (r:=r) (c:=c) Z.board) Z.signed i = Porch.row Z i := by
  simp only [row,board,keep_ok,cache_ok,save4_ok,assign,Porch.save,Porch.row,h]

theorem collect_eq (Z : Test r c) (H : Cache 13 Word) (h : Z.gamma = Word.zero) :
    collect (board (r:=r) (c:=c) Z.board) Z H = Timber.collect Z H := by
  simp only [collect,Timber.collect,row_eq Z h]

theorem run_eq (D : Board (fun i => r i+1) (c+1)) :
    run (board (r:=r) (c:=c) D) D = Joint.run (r:=r) (c:=c) D := by
  rw [← Auction.run_eq]
  funext dy X H depth fuel R M
  unfold run Auction.run
  dsimp only
  rw [collect_eq (Z := (⟨D,X,dy,Word.zero,false,depth⟩ : Test r c)) H rfl]

end N18.Radial.Fast.Refine.Latitude.Depot
