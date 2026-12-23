import N18.Radial.ChartTinyArchFjordRidge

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
variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p p' : Arch.Directed.Pair}

theorem partner_due (h : Setup g Q.T) {q : ℚ} (d : Dilation g Q.T q)
    (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north ≠ true) (hp : p.check = true) (hd : Account q p p')
    (h₀ : 0 ≤ l) {f : ℚ} (hf : l ≤ f) (hu : f < u)
    {x : Table} (hx : x ∈ (panel Q.T B (q*f) (q*u)).cut 1) :
    beam ((Floe.ridge g (directions B) l u).times (lead r g (directions B) l (Fjord.stretch g*u)))
      (B.ring.y Q.T x.1.1/q) ≤ Arch.Directed.net Q p' x := by
  have hx' := larger d (h₀.trans hf) hu hx
  have hz := B.sector.other _ hx.1.1 (fun e => hn ((north_iff B).mpr e))
  have hi : x ∈ B.sector.area Q.T l (↑(Fjord.stretch g*u):ℝ) :=
    ⟨hx'.1.1.1,⟨(Rat.cast_le.mpr hf).trans hx'.1.1.2.1.1,hx'.1.1.2.1.2⟩,hx'.1.1.2.2⟩
  have hv := sight h hb hi
  have hy : 0 ≤ B.ring.y Q.T x.1.1 := (Rat.cast_nonneg.mpr h₀).trans hi.2.1.1
  have ha : (0:ℝ) ≤ lead r g (directions B) l (Fjord.stretch g*u) := Rat.cast_nonneg.mpr (toll_nn ..)
  have hb' : (0:ℝ) ≤ follow r g (directions B) l (Fjord.stretch g*u) := Rat.cast_nonneg.mpr (toll_nn ..)
  let z := Vane.longitude (positionAt g B l (Fjord.stretch g*u))
  refine le_trans ?_ (lower (y := z) d.pos.le hd
    ((projected h B l (Fjord.stretch g*u)).longitude hv) Q)
  rw [beam_times,bill_partner (rate_ok hp z).2 hz,mul_zero,sub_zero,congrArg Q.f (B.sector.tag_eq _ hi)]
  refine le_trans ?_ (full_price h k hx.1.2 hv hy)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (Floe.ridge_le h d hv hy) ha)
    (mul_nonneg hb' (le_max_left ..))

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
