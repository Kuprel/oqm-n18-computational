import N18.Radial.ChartMidMeridianSail
import N18.Radial.ChartMidMeridianJourneyProof

namespace N18.Radial.TinyNative.Delta.Meridian.Sail
open Shifted Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (ring_eq arcs_eq)

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem panels_eq (F : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (s : Fence) :
    panels F g r pair s = (Quick.arcRow s.n).map (Sky.field F g r pair s) := by
  simp only [panels,ring_eq,arcs_eq]
  rfl

theorem build_eq (D : Key → Node) (g : Base) (r : Rates)
    (ss : List Fence) (ts : List Track) :
    build D g r ss ts = Travel.build D g r ss ts := by
  have e := funext (panels_eq (Outline.family D) g r (Forge.sheets r g))
  simp only [build,e,Travel.build]

theorem deduction_eq (D : Key → Node) (q : ℚ) (k : Key) :
    deduction q (D k).m = Balance.deduction D q k := by
  rw [deduction,← Rat.floor_intCast_div_natCast,Balance.deduction]
  apply congrArg Int.floor
  push_cast
  rw [mul_div_right_comm,← div_mul_div_comm,Rat.num_div_den,Rat.num_div_den]

theorem charge_eq (D : Key → Node) (r : Meter.Rate) (q : ℚ) :
    charge D r q = Balance.charge D r q := by
  simp only [charge,deduction_eq,Balance.charge]

theorem rate_eq (p : Vane.Pane) : Table.rate p = Meter.rate p := by
  simp only [Table.rate,Meter.rate,Outline.scaled_eq,Quick.up]

theorem pack_eq (D : Key → Node) (z : Sector) : pack D z = Balance.pack D z := by
  simp only [pack,ticket,charge_eq,rate_eq,Balance.pack,Balance.ticket]

theorem cache_eq (D : Key → Node) (g : Base) (b : Journal.Book) :
    cache D g b = Balance.cache D g b := by
  simp only [cache,Balance.cache,funext (pack_eq D)]

end N18.Radial.TinyNative.Delta.Meridian.Sail
