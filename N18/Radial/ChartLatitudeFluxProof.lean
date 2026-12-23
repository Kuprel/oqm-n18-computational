import N18.Radial.ChartLatitudeFluxFee

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 8192

namespace Tile
variable (z : Tile) {D : Rotation} {s : Stream.Slice} {u : ℝ} {i : ℕ} {x : Table}

theorem scaled_list {I : Type} (l : List I) (F : I → ℚ) (r : ℝ) :
    (l.map fun j => r * (F j:ℝ)).sum = r * ((l.map F).sum:ℚ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Rat.cast_add,mul_add]

def total (s : Stream.Slice) (v : Axis → ℚ) :=
  ((List.range (2^s.n)).map fun i => z.face.fee Pole.Native.table s i v).sum

theorem all_fees {K : Bank.Rates} {v : Axis → ℚ} {k : Axis}
    (hv : ∀ j, K k j ≤ (v j:ℝ))
    (hh : s.h.interval.Holds D.h) (hw : s.w.interval.Holds D.w) (he : D.ε = 1)
    (hu : 0 ≤ u) (hm : u ≤ s.δ) (hs : (s.δ:ℝ) ≤ 1/10) :
    Major (z.region D (s.δ*u) u) (Arch.Directed.billAt K k) (u * (z.total s v:ℝ)) := by
  rw [total,← scaled_list]
  exact Major.list (S := fun i => z.bin s i D u) (List.range (2^s.n))
    (fun _ hi => z.fee hv hh hw he hu hm hs (List.mem_range.mp hi)) (fun _ => z.cover)

theorem split_total (s : Stream.Slice) (v : Axis → ℚ) (u : ℝ) :
    (Tile.all.map fun z => u * (z.total s v:ℝ)).sum =
      u * (Stream.value Pole.Native.table s v:ℝ) := by
  rw [scaled_list,Stream.value,← faces]
  simp only [List.map_map,Function.comp_def,total]

end Tile

def Contains (s : Stream.Slice) (l r μ : ℝ) :=
  ∀ D : Rotation, l ≤ D.h → D.h ≤ r → μ ≤ D.w →
    s.h.interval.Holds D.h ∧ s.w.interval.Holds D.w

theorem speed_of_value {s : Stream.Slice} {K : Bank.Rates} {U : Axis → Axis → ℚ}
    {l r μ : ℝ} (hm : 0 < μ) (hs : (s.δ:ℝ) ≤ 1/10)
    (hc : Contains s l r μ) (hk : ∀ i j, K i j ≤ (U i j:ℝ)) :
    Speed K l r μ s.δ (fun i => Stream.value Pole.Native.table s (U i)) := by
  intro D E hl hr hd hw _ he _ hu h
  obtain ⟨hh,hg⟩ := hc D hl (hd.trans hr) hw
  have hn := div_nonneg (sub_nonneg.mpr hd) hm.le
  let cost := fun z : Tile => fun i : Axis => ((E.h-D.h)/μ) * (z.total s (U i):ℝ)
  have hc := h.transit (K := K) (cost := cost)
    (fun z _ i => z.all_fees (hk i) hh hg he hn hu hs)
  exact hc.widen fun i => (Tile.split_total s (U i) _).le

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
