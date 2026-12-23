import N18.Radial.ChartFirstInlandYard
import N18.Radial.ChartFirstInlandPuntProof

namespace N18.Radial.TinyNative.Delta.Quick.Yard
open N18.Radial.Fast N18.Radial.Fast.ShortProduct
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_q)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem north_eq (l u z₀ z₁ q c a b D : ℚ) :
    north l u z₀ z₁ q c a b D = Fjord.north l u z₀ z₁ q c a b D := by
  simp only [north,Fjord.north,Punt.best_eq]

theorem mask_eq (F : Outline.Family) (g : Base) (b : BandData) (l u : ℚ) (P : Position) :
    mask (Punt.family F) g b l u P = Mast.mask F g b l u P := by
  simp only [mask,Punt.line_eq,Punt.sample_eq,Punt.angle,Punt.value_eq,Bolt.mul_eq,
    ShortProduct.mul_eq,Word.subB_eq,Mast.mask,Position.weights,Position.angle,Glint.ratios]

theorem retain_eq (q : ℚ) (D : Key → Node) (r : PairedRates.Bundle) (g : Base)
    (p : Directed.Pair) (R : Inlet.Ledger) (pair : Forge.Settings × Forge.Settings)
    (F : Outline.Family) :
    retain q D r g p R pair (Punt.family F) = Mast.retain q D r g p R pair F := by
  funext t
  simp only [retain,Mast.retain,mask_eq,north_eq,Punt.value_eq]

theorem direct_eq (D : Key → Node) (r : PairedRates.Bundle) (g : Base)
    (p : Directed.Pair) (R : Inlet.Ledger) (pair : Forge.Settings × Forge.Settings)
    (F : Outline.Family) :
    direct D r g p R pair (Punt.family F) = Mast.direct D r g p R pair F := by
  funext t
  simp only [direct,Mast.direct,mask_eq,Punt.north_eq,Punt.value_eq]

theorem stock_eq (r : PairedRates.Bundle) (x : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :
    stock r x p ts = Mast.stock r x p ts := by
  simp only [stock,Mast.stock,retain_eq]

theorem rows_eq (s : ℚ) (r : PairedRates.Bundle) (x : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :
    rows s r x p ts = Mast.rows s r x p ts := by
  simp only [rows,Mast.rows,retain_eq]

theorem harbor_eq (r : PairedRates.Bundle) (x : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :
    harbor r x p ts = Mast.harbor r x p ts := by
  simp only [harbor,Mast.harbor,direct_eq]

end N18.Radial.TinyNative.Delta.Quick.Yard
