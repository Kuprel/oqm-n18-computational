import N18.Radial.ChartFirstInlandQuotesProof
import N18.Radial.ChartFirstInlandKetch
import N18.Radial.ChartFirstInlandTransitProof
import N18.Radial.ChartFirstInlandPairedRatesProof

namespace N18.Radial.TinyNative.Delta.Quick.Ketch
open N18.Radial.Fast N18.Radial.Fast.ShortProduct

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem tile_eq (g : Base) (q : ℚ) (y : Parcel) :
    tile g (start g q y.b y.l y.u) y = Fjord.tile q g y := by
  simp only [tile,start,Strata.position_eq,Fjord.tile,Sky.tile]
  split <;> rfl

theorem strip_eq (g : Base) (q : ℚ) (a : Corridor) :
    strip g q a = (Quick.strip a).map (Fjord.tile q g) := by
  have h (s : Fence) (w : Arc) :
      tile g (start g q ⟨a.k,a.b,a.pos,arc 0 0⟩ s.l s.u) ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩ =
        Fjord.tile q g ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩ :=
    tile_eq g q ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩
  simp only [strip,Quick.strip,List.map_flatMap,List.map_map,Function.comp_def,h]

theorem board_eq (x : Desk) :
    board x = Fjord.board x.frame (Quick.precompute x) := by
  simp only [board,Fjord.board,Quick.precompute,List.map_flatMap,funext (strip_eq _ _)]

theorem slim_eq : slim = Sky.slim := by
  funext g b P l u v
  simp only [slim,Sky.slim,Outline.scaled_eq,up]

theorem retain_eq (q : ℚ) (D : Key → Node) (r : Rates) (g : Base) (p : Directed.Pair)
    (R : Inlet.Ledger) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family) :
    retain q D (PairedRates.prepare r) g p R pair F = Fjord.retain q D r g p R pair F := by
  funext t
  simp only [retain,PairedRates.toll_eq,Fjord.retain,slim_eq]

theorem stock_eq (x : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :
    stock (PairedRates.prepare x.rates) x p ts = Cloud.stock (Fjord.rows 0 x p ts) := by
  simp only [stock,Cloud.stock,Fjord.rows,List.flatMap_map,retain_eq]

theorem rows_eq (s : ℚ) (x : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :
    rows s (PairedRates.prepare x.rates) x p ts = Fjord.rows s x p ts := by
  simp only [rows,Fjord.rows,retain_eq]

theorem steps_eq (U : Cells) (a : Values) (bs : List Block) (n : ℕ) (w : Values) :
    steps U a bs n w = Sail.steps U a bs n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [steps,Sail.steps,Transit.arrange_eq,ih]

end N18.Radial.TinyNative.Delta.Quick.Ketch
