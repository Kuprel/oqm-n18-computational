import N18.Radial.ChartMidOutlineHat

namespace N18.Radial.TinyNative.Delta.Quick.Outline
open N18.Radial.Fast

theorem scaled_eq (x : ℚ) : Ticks.scaled x = down x := by
  rw [Ticks.scaled,down,← Rat.floor_intCast_div_natCast]
  apply congrArg Int.floor
  push_cast
  rw [mul_div_right_comm,Rat.num_div_den]

theorem pack_eq (b : Block) : pack b = Quick.pack b := by
  simp only [pack,scaled_eq,Quick.pack,readBasis,up]

theorem retain_eq (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (b : BandData) (l u : ℚ) :
    retain D r g p (Ticks.table p) (Forge.sheets r g) (family D) b l u =
      Delta.retain D r g p b l u := by
  rw [← Forge.retain_eq]
  simp only [retain,Forge.retain,mask_eq,exposure]

theorem stockFor_eq (x : Desk) (p : Values) (ts : List Parcel) :
    stockFor x p ts = Quick.stockFor x p ts := by
  simp only [stockFor,retain_eq,Quick.stockFor]
  exact congrArg (fun f => List.map f _) (funext pack_eq)

end N18.Radial.TinyNative.Delta.Quick.Outline
