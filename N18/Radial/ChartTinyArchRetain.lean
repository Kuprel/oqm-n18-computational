import N18.Radial.ChartTinyArchPieces

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def discard (T : Tilt) (g : Base) (B : Panel) (l u : ℚ) :=
  piece T B l (firstY g (directions B) l u)

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p : Values}

theorem discard_other {T : Tilt} {x : Table} (hx : x ∈ discard T g B l u) : ¬ primary x := by
  apply B.sector.other _ hx.1
  intro hn
  unfold discard at hx
  rw [firstY,if_pos ((north_iff B).mpr hn)] at hx
  exact (piece_lt hx).not_ge hx.1.2.1.2

theorem discard_cover (h : Setup g Q.T) (hb : B.good) (l u : ℚ) :
    Cover (fun _ => 0) (regular (discard Q.T g B l u))
      (cutLoss Native.table g (directions B) l u) := by
  let f := firstY g (directions B) l u
  change Cover (fun _ => 0) (regular (piece Q.T B l f))
    (if l < f then [⟨meters g B l f,0,0,1⟩] else [])
  split
  · next hf => exact (zero_cover (Q := Q) h hb hf).restrict (piece_sub hf)
  next hf => exact Cover.nil (piece_mono (le_of_not_gt hf))

theorem retained_cover (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hp : Grounded p) (ha : Alone p) (h₀ : 0 ≤ l) (hl : l < u)
    (hv : ∀ b ∈ retain Native.table r g p (directions B) l u, Ordered b) :
    Cover (due Q p) (regular (piece Q.T B (firstY g (directions B) l u) u))
      (retain Native.table r g p (directions B) l u) := by
  rw [retain] at hv ⊢
  rw [firstY]
  by_cases hn : (directions B).north = true
  · rw [if_pos hn] at hv
    rw [if_pos hn,if_pos hn]
    exact (north_cover h k hb hn hp h₀ hl (hv _ (List.mem_cons_self ..))).restrict (piece_sub hl)
  rw [if_neg hn] at hv
  rw [if_neg hn,if_neg hn]
  let L := ridge g (directions B) l u
  let f := L.breakpoint l u
  have hf : l ≤ f := by
    have m := (firstY_mem g (directions B) hl.le).1
    rw [firstY,if_neg hn] at m
    exact m
  let v := L.times (lead r g (directions B) l u)
  change ∀ b ∈ (if f < u then [v.block (meters g B f u) f u] else []), Ordered b at hv
  change Cover _ (regular (piece Q.T B f u))
    (if f < u then [v.block (meters g B f u) f u] else [])
  split
  · next hu =>
    rw [if_pos hu] at hv
    have hz : (panel Q.T B f u).Good (due Q p) (v.block (meters g B f u) f u) :=
      good_beam (L := v) h hb hu (hv _ (List.mem_cons_self ..))
        (fun _ hx => partner_due h k hb hn ha h₀ hf hx)
    have hh := hz.solo
    rw [show (v.block (meters g B f u) f u).frac = 1 by rfl,Rat.cast_one] at hh
    exact hh.restrict (piece_sub hu)
  next hu => exact Cover.nil (piece_mono (le_of_not_gt hu))

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
