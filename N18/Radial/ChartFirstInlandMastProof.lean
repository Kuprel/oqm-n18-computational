import N18.Radial.ChartFirstInlandMastMass

namespace N18.Radial.TinyNative.Delta.Quick.Mast
open N18.Radial.Fast N18.Radial.Fast.ShortProduct

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem sharper_debit (D : Key → Node) (e : Envelope) (p : Directed.Pair)
    (R : Inlet.Ledger) (v : Word) (z : ℚ) (g : Base) (b : BandData)
    (l u : ℚ) (P : Position) :
    Pier.debit D (sharper g b l u P e) p R v z = Pier.debit D e p R v z := rfl

theorem sharper_block (g : Base) (b : BandData) (l u : ℚ) (P : Position)
    (e : Envelope) (B : Beam) (a w : ℚ) :
    B.block (sharper g b l u P e) a w = Sky.slim g b P l u (B.block e a w) := by
  rw [← Ketch.slim_eq]
  simp only [Beam.block,sharper,Ketch.slim,Outline.scaled_eq,up]

theorem retain_eq (q : ℚ) (D : Key → Node) (r : Rates) (g : Base) (p : Directed.Pair)
    (R : Inlet.Ledger) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family) :
    retain q D (PairedRates.prepare r) g p R pair F = Fjord.retain q D r g p R pair F := by
  funext t
  simp only [retain,mask_eq,sharper_debit,sharper_block,PairedRates.toll_eq,Fjord.retain]

theorem direct_eq (D : Key → Node) (r : Rates) (g : Base) (p : Directed.Pair)
    (R : Inlet.Ledger) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family) :
    direct D (PairedRates.prepare r) g p R pair F = Jet.retain D r g p R pair F := by
  funext t
  simp only [direct,mask_eq,sharper_debit,sharper_block,PairedRates.toll_eq,Jet.retain]

theorem stock_eq (x : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :
    stock (PairedRates.prepare x.rates) x p ts = Cloud.stock (Fjord.rows 0 x p ts) := by
  simp only [stock,Cloud.stock,Fjord.rows,List.flatMap_map,retain_eq]

theorem rows_eq (s : ℚ) (x : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :
    rows s (PairedRates.prepare x.rates) x p ts = Fjord.rows s x p ts := by
  simp only [rows,Fjord.rows,retain_eq]

theorem harbor_eq (x : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :
    harbor (PairedRates.prepare x.rates) x p ts = Cloud.stock (Jet.rows 0 x p ts) := by
  simp only [harbor,Cloud.stock,Jet.rows,List.flatMap_map,direct_eq]

end N18.Radial.TinyNative.Delta.Quick.Mast
