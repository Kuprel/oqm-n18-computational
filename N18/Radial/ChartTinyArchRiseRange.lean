import N18.Radial.ChartTinyArchRiseModel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Arch.Skewed
open Floe (Dilation larger top_gt)

theorem fixed_sign {v : ℚ} {g : Base} {T : Tilt} {y : Plot} {q : ℚ} {x : Table}
    (h : Setup g T) (d : Dilation g T q) (hb : y.b.good) (h₀ : 0 ≤ y.l) (hl : y.l < y.u)
    (hx : x ∈ piece T y.b (q*y.l) (q*y.u))
    (hR : Interior x.1.1)
    (he : Cloud.fixed v (tile (Fjord.stretch g) g (parcel y)) = true) :
    sheltered v x := by
  have hx' := larger d h₀ hl (piece_sub (mul_lt_mul_of_pos_left hl d.pos) ⟨hx,hR⟩)
  have hl' := top_gt d h₀ hl
  have hy : (y.l:ℝ) < (y.b.strip T).y x.1.1 := by
    have ht := hx'.2.1
    change 0 < ((y.b.strip T).y x.1.1-y.l)/(↑(Fjord.stretch g*y.u)-y.l) at ht
    have hg := (lt_div_iff₀ (sub_pos.mpr (Rat.cast_lt.mpr hl'))).mp ht
    rw [zero_mul] at hg
    exact sub_pos.mp hg
  refine Skewed.fixed_sign h hb hl' ⟨piece_mem hx'.1.1 hy,hR⟩ ?_
  by_cases hn : (directions y.b).north = true <;>
    simp only [tile,parcel,hn,Bool.false_eq_true,↓reduceIte,Cloud.fixed,Foam.fixed,sweepAt] at he ⊢ <;>
    exact he

open Ribbon (Fan hit panels)

theorem full (f : Fan) (T : Tilt) {q : ℚ} (hq : 1 ≤ q) {P : Route} (h : usable P = true) :
    ∀ᵐ x ∂tableLaw, ∃ p ∈ panels f P, x ∈ piece T p.b (q*p.l)
      (q*p.u) := by
  filter_upwards [no_roots T] with x hx
  obtain ⟨w,hw,he,hy⟩ := Ring.cover T x
  let a := q
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast hq
  have ha := zero_lt_one.trans_le h₁
  have hy' := lt_of_le_of_ne hy.1 (hx w hw).symm
  have h' : w.y T x.1.1 / a ∈ Ioc ((0:ℚ):ℝ) w.span := by
    rw [Rat.cast_zero]
    exact ⟨div_pos hy' ha,(div_le_self hy.1 h₁).trans hy.2⟩
  obtain ⟨s,hs,hv⟩ := reaches_hit (List.all_eq_true.mp h w hw) h'
  obtain ⟨j,hj,hθ⟩ := hit f w.b s.n (rect_range T.rot x.1.1).2
  have hl : ((a*s.l:ℚ):ℝ) < w.y T x.1.1 := by
    rw [Rat.cast_mul,mul_comm]
    exact (lt_div_iff₀ ha).mp hv.1
  have hu : w.y T x.1.1 ≤ ((a*s.u:ℚ):ℝ) := by
    rw [Rat.cast_mul,mul_comm]
    exact (div_le_iff₀ ha).mp hv.2
  refine ⟨⟨⟨w,j.1,j.2⟩,s.l,s.u⟩,List.mem_flatMap.mpr ⟨w,hw,List.mem_flatMap.mpr
    ⟨s,hs,List.mem_map.mpr ⟨j,hj,rfl⟩⟩⟩,
    piece_mem ⟨?_,⟨hl.le,hu⟩,hθ⟩ hl⟩
  exact congrArg (fun z : Table => (z.1.2,z.2)) he

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
