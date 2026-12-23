import N18.Radial.ChartMidMeridianSounderEq
import N18.Radial.ChartMidMeridianSignedRegion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Shore
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

open Sounder

theorem member {cs : List Balance.Cell} {c : Balance.Cell} (hc : c ∈ cs) :
    (bounds cs c.info.band.low).lo ≤ c.info.source.z.a ∧
    c.info.source.z.b ≤ (bounds cs c.info.band.low).hi := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rw [Sounder.bounds,List.foldr_cons]
    simp only [Sounder.extend]
    rcases List.mem_cons.mp hc with h|h
    · subst a
      rw [if_pos rfl]
      exact ⟨min_le_right ..,le_max_right ..⟩
    split
    · exact ⟨min_le_of_left_le (ih h).1,le_max_of_le_left (ih h).2⟩
    exact ih h

theorem rat_le {a b : ℤ} (h : (rat a:ℝ) ≤ rat b) : a ≤ b := by
  rw [Fleet.rat_cast,Fleet.rat_cast,div_le_div_iff_of_pos_right Fleet.radix_r] at h
  exact_mod_cast h

theorem check_ok {cs : List Balance.Cell} {c : Balance.Cell} {z : Meridian.Sector} {a : ℝ}
    (hc : c ∈ cs) (he : z.band.low = c.info.band.low) (h : c.info.source.z.interval.Holds a)
    (hz : z.source.z.interval.Holds a) : Sounder.check cs z = true := by
  obtain ⟨lo,hi⟩ := member hc
  have hu := hold_rat h
  have hv := hold_rat hz
  rw [Sounder.check,hits,he]
  exact decide_eq_true ⟨lo.trans ((rat_le (hu.1.trans hu.2)).trans hi),
    lo.trans (rat_le (hu.1.trans hv.2)),(rat_le (hv.1.trans hu.2)).trans hi⟩

theorem seen {T : Tilt} (h : Setup g T) {p : Plot} (hg : p.b.good) {x : Table}
    (hx : x ∈ patch T p) :
    (stamp g r p).info.source.z.interval.Holds (Hats.height x.1.1) := by
  have hd := sight h hg hx.1.1
  have he := Arch.projected h p.b p.l p.u
  change (positionAt g p.b p.l p.u).z.interval.Holds (Hats.height x.1.1)
  exact he.z.symm ▸ hd.z

def selected (g : Base) (r : TinyNative.Delta.Rates) (cs : List Balance.Cell)
    (ss : List Fence) :=
  Sounder.make (TinyNative.stash Native.table).val g r cs ss

theorem selected_eq (g : Base) (r : TinyNative.Delta.Rates) (cs : List Balance.Cell)
    (ss : List Fence) :
    selected g r cs ss = ((panels ss).filter fun p =>
      Sounder.check cs (stamp g r p).info).map (stamp g r) := by
  rw [selected,Sounder.make_eq]
  have he := Firth.primary_eq g r ss
  unfold Firth.primaryCells at he
  rw [he,List.filter_map]
  rfl

end Grid.Joint.Shore
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
