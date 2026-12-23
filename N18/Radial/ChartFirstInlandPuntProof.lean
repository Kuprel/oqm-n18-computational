import N18.Radial.ChartFirstInlandPuntHat

namespace N18.Radial.TinyNative.Delta.Quick.Punt
open N18.Radial.Fast N18.Radial.Fast.ShortProduct
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_q)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem mass_at (r : Factor) (A : Arc) (k e : Word) (j : Fin 3) :
    (mass r A k e).get j = value (Mast.top r A k e j) := by
  fin_cases j <;> rfl

theorem mass_eq (r : Factor) (A : Arc) (k : Word) (L : ℚ) :
    mass r A k (encode L) = Outline.amounts r A k L := by
  have h (j : Fin 3) : (mass r A k (encode L)).get j = (Outline.amounts r A k L).get j := by
    rw [mass_at,value_eq,Mast.top_eq,Outline.amounts,get_ofFn]
    rfl
  apply Vector.ext
  intro j hj
  exact h ⟨j,hj⟩

theorem mask_eq (F : Outline.Family) (g : Base) (b : BandData) (l u : ℚ) (P : Position) :
    mask (family F) g b l u P = Outline.mask F g b l u P := by
  simp only [mask,line_eq,sample_eq,angle,mass_eq,value_eq,Bolt.mul_eq,ShortProduct.mul_eq,
    Word.subB_eq,Outline.mask,Position.weights,Position.angle,ratios]

theorem partition_eq (D : Key → Node) (r : PairedRates.Bundle) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family) (q : Word) :
    partition D r g p t pair (family F) q = PairedRates.partition D r g p t pair F q := by
  funext x
  simp only [partition,retain,mask_eq,north_eq,value_eq,PairedRates.partition,PairedRates.retain]

theorem stock_eq (r : PairedRates.Bundle) (d : Desk) (p : Values) :
    stock r d p = PairedRates.stock r d p := by
  simp only [stock,PairedRates.stock,partition_eq]

end N18.Radial.TinyNative.Delta.Quick.Punt
