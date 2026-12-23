import N18.Radial.ChartTinyArchFjordModel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {q : ℚ}
    {p p' : Arch.Directed.Pair}

theorem active_cover (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p')
    (k : Prepared r Q) {y : Plot} (hb : y.b.good)
    (hp : p.check = true) (h₀ : 0 ≤ y.l) (hl : y.l < y.u)
    (hv : ∀ b ∈ retainAt Native.table r g p (parcel y), Ordered b) :
    Cover (Arch.Directed.net Q p') (regular (active Q.T g q y.b y.l y.u))
      (retainAt Native.table r g p (parcel y)) := by
  by_cases hn : (directions y.b).north = true
  · rw [north_eq r g p y hn] at hv ⊢
    simp only [active,splitY,factor,hn,↓reduceIte,one_mul]
    exact (Floe.north_active h d hd k hb hn hp h₀ hl (hv _ (List.mem_cons_self ..))).restrict
      (piece_sub hl)
  rw [partner_eq r g p y hn] at hv ⊢
  simp only [active,splitY,factor,if_neg hn]
  let L := ridge g (directions y.b) y.l y.u
  let f := L.breakpoint y.l y.u
  have hf : y.l ≤ f := by
    have m := (splitY_mem g (directions y.b) hl.le).1
    rw [splitY,if_neg hn] at m
    exact m
  let R := L.times (lead r g (directions y.b) y.l (Fjord.stretch g*y.u))
  change ∀ b ∈ (if f < y.u then [R.block (aligned g y.b f y.u) f y.u] else []), Ordered b at hv
  change Cover _ (regular (piece Q.T y.b (q*f) (q*y.u)))
    (if f < y.u then [R.block (aligned g y.b f y.u) f y.u] else [])
  split
  · next hu =>
    rw [if_pos hu] at hv
    have hz := layer_active (L := R) h hb d (h₀.trans hf) hu (hv _ (List.mem_cons_self ..))
      (fun _ hx => Floe.partner_due h d k hb hn hp hd h₀ hf hu hx)
    have hh := hz.solo
    rw [show (R.block (aligned g y.b f y.u) f y.u).frac = 1 by rfl,Rat.cast_one] at hh
    exact hh.restrict (piece_sub (mul_lt_mul_of_pos_left hu d.pos))
  next hu =>
    exact Cover.nil (piece_mono (mul_le_mul_of_nonneg_left (le_of_not_gt hu) d.pos.le))

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
