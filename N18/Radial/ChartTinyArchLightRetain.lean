import N18.Radial.ChartTinyArchLightNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Light
open Arch.Directed

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p : Arch.Directed.Pair}

theorem active_cover (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hp : p.check = true) (h₀ : 0 ≤ l) (hl : l < u)
    (hv : ∀ b ∈ Lumen.retainAt Native.table r g p (directions B) l u, Ordered b) :
    Cover (Arch.Directed.net Q p) (regular (piece Q.T B (firstY g (directions B) l u) u))
      (Lumen.retainAt Native.table r g p (directions B) l u) := by
  rw [Lumen.retainAt,Lumen.slim,TinyNative.Delta.Directed.retainAt,retain] at hv ⊢
  simp only [firstY] at hv ⊢
  by_cases hn : (directions B).north = true
  · simp only [if_pos hn,List.map_cons,List.map_nil] at hv ⊢
    exact (north_active h k hb hn hp h₀ hl (hv _ (List.mem_cons_self ..))).restrict (piece_sub hl)
  simp only [if_neg hn] at hv ⊢
  let L := ridge g (directions B) l u
  let f := L.breakpoint l u
  have hf : l ≤ f := by
    have m := (firstY_mem g (directions B) hl.le).1
    rw [firstY,if_neg hn] at m
    exact m
  split
  · next hu =>
    simp only [if_pos hu,List.map_cons,List.map_nil] at hv
    simp only [List.map_cons,List.map_nil]
    let v := L.times (lead r g (directions B) l u)
    let y := Vane.longitude (positionAt g B l u)
    have ha := (rate_ok hp y).2
    have ho := hv _ (List.mem_cons_self ..)
    rw [order_eq] at ho
    have hz : (panel Q.T B f u).Good (Arch.Directed.net Q p) (v.block (aligned g B f u) f u) :=
      beam_active h hb hu ho
        (fun x hx => by
          have hi : x ∈ B.sector.area Q.T l u :=
            ⟨hx.1.1.1,⟨(Rat.cast_le.mpr hf).trans hx.1.1.2.1.1,hx.1.1.2.1.2⟩,hx.1.1.2.2⟩
          exact (partner_due h k hb hn ha h₀ hf hx).trans (net_lower (y := y)
            ((projected h B l u).longitude (sight h hb hi)) Q p))
    have hh := hz.solo
    rw [show (v.block (aligned g B f u) f u).frac = 1 by rfl,Rat.cast_one] at hh
    change Cover _ _ [Lumen.replace g (directions B) f u (v.block (meters g B f u) f u)]
    rw [adjusted]
    exact hh.restrict (piece_sub hu)
  next hu => exact Cover.nil (piece_mono (le_of_not_gt hu))



end Light
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
