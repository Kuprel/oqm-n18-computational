import N18.Radial.ChartMidMeridianMenu
namespace N18.Interpolation.LabelLaw.Ball
namespace Chart.First.Inland.ParkPack
open N18.Radial Tiny.Focus Tiny.Focus.Ledger LanternPack
open TinyNative.Delta.Meridian

@[noinline] def extract (rows : List FareRow) (i k : ℕ) :=
  shelf ((rows.drop i).take k)

theorem extract_ok {rows : List FareRow} (hv : ∀ q ∈ rows, FareRow.valid q) (i k : ℕ) :
    ∀ q ∈ extract rows i k, FareRow.valid q :=
  shelf_ok fun q hq => hv q (List.mem_of_mem_drop (List.mem_of_mem_take hq))

@[noinline] def fee (s : Stamp) := TinyNative.tabulate s.tariff

def costs : Tree → List Lantern.Tariff
  | .leaf ts => ts.map fun s => (fee s).get
  | .above _ l r => costs l ++ costs r
  | .across _ l r => costs l ++ costs r

theorem costs_eq (u : Tree) : costs u = fees u := by
  induction u with
  | leaf ts =>
    have eq : (fun s : Stamp => (fee s).get) = Stamp.tariff := by
      funext s i
      exact Tiny.Pole.Native.get_eq _ _
    rw [costs,fees,eq]
  | above _ l r ih ij | across _ l r ih ij => rw [costs,fees,ih,ij]

end Chart.First.Inland.ParkPack
end N18.Interpolation.LabelLaw.Ball
