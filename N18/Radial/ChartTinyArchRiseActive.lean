import N18.Radial.ChartTinyArchRiseShape
import N18.Radial.ChartTinyArchRiseBeam
import N18.Radial.ChartTinyArchRisePartner
import N18.Radial.ChartTinyArchRiseNorth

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

open Arch.Directed
open Floe (Dilation Account splitY splitY_mem discard larger)

def space (T : Tilt) (g : Base) (q : ℚ) (B : Panel) (l u : ℚ) :=
  piece T B (q*splitY g (directions B) l u) (q*u)

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {q : ℚ}
    {p p' : Arch.Directed.Pair}

theorem active_cover (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p')
    (k : Prepared r Q) {y : Plot} (hb : y.b.good)
    (hp : p.check = true) (h₀ : 0 ≤ y.l) (hl : y.l < y.u)
    (hv : ∀ b ∈ retainAt Native.table r g p (parcel y), Ordered b) :
    Cover (fees q (Arch.Directed.net Q p')) (regular (space Q.T g q y.b y.l y.u))
      (lengthen q (retainAt Native.table r g p (parcel y))) := by
  by_cases hn : (directions y.b).north = true
  · rw [north_eq r g p y hn] at hv ⊢
    simp only [space,splitY,hn,↓reduceIte,lengthen,List.map_cons,List.map_nil]
    have hz := Rise.layer_active (L := northernBeam r g p y.b y.l y.u)
      (f := fees q (Arch.Directed.net Q p')) h hb d h₀ hl (hv _ (List.mem_cons_self ..))
      (fun x hx => by
        have hx' := larger d h₀ hl hx
        let z := Vane.longitude (positionAt g y.b y.l (Fjord.stretch g*y.u))
        apply (le_div_iff₀' (Rat.cast_pos.mpr d.pos : (0:ℝ)<q)).mpr
        refine le_trans ?_ (Floe.lower (y := z) d.pos.le hd
          ((projected h y.b y.l (Fjord.stretch g*y.u)).longitude (sight h hb hx'.1.1)) Q)
        exact Rise.north_due (l := y.l) (u := y.u) h d k hb hn (rate_ok hp z).1 h₀ hx')
    have hh := hz.solo
    simp only [raiseBy,Beam.block,Rat.cast_one] at hh ⊢
    exact hh.restrict (piece_sub (mul_lt_mul_of_pos_left hl d.pos))
  rw [partner_eq r g p y hn] at hv ⊢
  simp only [space,splitY,if_neg hn]
  let L := Floe.ridge g (directions y.b) y.l y.u
  let f := L.breakpoint y.l y.u
  have hf : y.l ≤ f := by
    have m := (splitY_mem g (directions y.b) hl.le).1
    rw [splitY,if_neg hn] at m
    exact m
  let R := L.times (lead r g (directions y.b) y.l (Fjord.stretch g*y.u))
  change ∀ b ∈ (if f < y.u then [R.block (aligned g y.b f y.u) f y.u] else []), Ordered b at hv
  change Cover _ (regular (piece Q.T y.b (q*f) (q*y.u)))
    (lengthen q (if f < y.u then [R.block (aligned g y.b f y.u) f y.u] else []))
  split
  · next hu =>
    rw [if_pos hu] at hv
    have hz := layer_active (L := R) h hb d (h₀.trans hf) hu (hv _ (List.mem_cons_self ..))
      (fun _ hx => Rise.partner_due h d k hb hn hp hd h₀ hf hu hx)
    have hh := hz.solo
    simp only [lengthen,List.map_cons,List.map_nil,raiseBy,Beam.block,Rat.cast_one] at hh ⊢
    exact hh.restrict (piece_sub (mul_lt_mul_of_pos_left hu d.pos))
  next hu =>
    exact Cover.nil (piece_mono (mul_le_mul_of_nonneg_left (le_of_not_gt hu) d.pos.le))

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
