import N18.Radial.ChartLatitudeFluxLinear

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger
open Pole Fixed Fixed.Interval
namespace Linear
variable (z : Tile) {D : Rotation} {s : Stream.Slice} {u : ℝ} {i : ℕ}

def value (s : Stream.Slice) (v : Axis → ℚ) :=
  (Stream.faces.map fun f => ((List.range (2^s.n)).map fun i => amount f s i v).sum).sum

def total (s : Stream.Slice) (v : Axis → ℚ) :=
  ((List.range (2^s.n)).map fun i => amount z.face s i v).sum

theorem all_fees {K : Bank.Rates} {v : Axis → ℚ} {k : Axis}
    (hv : ∀ j, K k j ≤ (v j:ℝ))
    (hh : s.h.interval.Holds D.h) (hw : s.w.interval.Holds D.w) (he : D.ε = 1)
    (hu : 0 ≤ u) (hm : u ≤ s.δ) (hs : (s.δ:ℝ) ≤ 1/10) :
    Major (z.region D (s.δ*u) u) (Arch.Directed.billAt K k) (u * (total z s v:ℝ)) := by
  rw [total,← Tile.scaled_list]
  exact Major.list (S := fun i => z.bin s i D u) (List.range (2^s.n))
    (fun _ hi => fee z hv hh hw he hu hm hs (List.mem_range.mp hi)) (fun _ => z.cover)

theorem split_total (s : Stream.Slice) (v : Axis → ℚ) (u : ℝ) :
    (Tile.all.map fun z => u * (total z s v:ℝ)).sum =
      u * (value s v:ℝ) := by
  rw [Tile.scaled_list,value,← Tile.faces]
  simp only [List.map_map,Function.comp_def,total]

theorem speed_of_value {s : Stream.Slice} {K : Bank.Rates} {U : Axis → Axis → ℚ}
    {l r μ : ℝ} (hm : 0 < μ) (hs : (s.δ:ℝ) ≤ 1/10)
    (hc : Contains s l r μ) (hk : ∀ i j, K i j ≤ (U i j:ℝ)) :
    Speed K l r μ s.δ (fun i => value s (U i)) := by
  intro D E hl hr hd hw _ he _ hu h
  obtain ⟨hh,hg⟩ := hc D hl (hd.trans hr) hw
  have hn := div_nonneg (sub_nonneg.mpr hd) hm.le
  let cost := fun z : Tile => fun i : Axis => ((E.h-D.h)/μ) * (total z s (U i):ℝ)
  have hc := h.transit (K := K) (cost := cost)
    (fun z _ i => all_fees z (hk i) hh hg he hn hu hs)
  exact hc.widen fun i => (split_total s (U i) _).le

end Linear

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
