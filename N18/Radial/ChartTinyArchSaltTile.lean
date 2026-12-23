import N18.Radial.ChartTinyArchSaltSign

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Signed
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Floe

theorem fixed_tile {g : Base} {T : Tilt} {y : Plot} {q : ℚ} {x : Table}
    (h : Setup g T) (d : Dilation g T q) (hb : y.b.good) (h₀ : 0 ≤ y.l) (hl : y.l < y.u)
    (hx : x ∈ piece T y.b (Floe.factor q (directions y.b)*y.l) (Floe.factor q (directions y.b)*y.u))
    (hR : Interior x.1.1)
    (he : Salt.fixed (Fjord.tile (Fjord.stretch g) g (parcel y)) = true) :
    sheltered x := by
  by_cases hn : (directions y.b).north = true
  · simp only [Floe.factor,if_pos hn,one_mul] at hx
    simp only [Fjord.tile,parcel,hn,↓reduceIte,Sky.tile,Salt.fixed] at he
    exact Signed.fixed_sign h hb hl ⟨hx,hR⟩ he
  simp only [Floe.factor,if_neg hn] at hx
  have hx' := larger d h₀ hl (piece_sub (mul_lt_mul_of_pos_left hl d.pos) ⟨hx,hR⟩)
  have hl' := top_gt d h₀ hl
  have hy : (y.l:ℝ) < (y.b.strip T).y x.1.1 := by
    have ht := hx'.2.1
    change 0 < ((y.b.strip T).y x.1.1-y.l)/(↑(Fjord.stretch g*y.u)-y.l) at ht
    have hg := (lt_div_iff₀ (sub_pos.mpr (Rat.cast_lt.mpr hl'))).mp ht
    rw [zero_mul] at hg
    exact sub_pos.mp hg
  refine Signed.fixed_sign h hb hl' ⟨piece_mem hx'.1.1 hy,hR⟩ ?_
  simp only [Fjord.tile,parcel,hn,Bool.false_eq_true,↓reduceIte,Salt.fixed,sweepAt] at he ⊢
  exact he


def guard (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (v : Values) (y : Parcel) :=
  Salt.fixed (Fjord.tile (Fjord.stretch g) g y) || (sift (Floe.retainAt D r g p y) v).isEmpty

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
