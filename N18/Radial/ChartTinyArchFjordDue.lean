import N18.Radial.ChartTinyArchFjordSupport

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Berth

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p : Values}

theorem north_due (h : Setup g Q.T) {q : ℚ} (d : Dilation g Q.T q) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hp : Grounded p) (hl : 0 ≤ l) {x : Table}
    (hx : x ∈ (panel Q.T B l u).cut 1) :
    let P := positionAt g B l u
    let d := settle Native.table (meters g B l u) p (rat P.z.a)
    let L := Fjord.north l u (rat P.z.a) (rat P.z.b) (Fjord.stretch g) (basic g)
      (lead r g (directions B) l u) (follow r g (directions B) l u) d
    beam L (B.ring.y Q.T x.1.1) ≤ Q.f x - q*bill mark (vector p) x := by
  have he := (north_iff B).mp hn
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hc : B.ring.C = .axis := by
    cases f : B.ring.C <;> simp [f,Circle.straight] at h₁ ⊢
  have hv := sight h hb hx.1.1
  have hv' := (projected h B l u).z
  have hy : 0 ≤ B.ring.y Q.T x.1.1 :=
    le_trans (Rat.cast_nonneg.mpr hl) hx.1.1.2.1.1
  have hq := full_price h k hx.1.2 hv hy
  rw [hc,h₂,Q.T.north_offset] at hq
  have hm := (billed_ok h hb hx).1
  rw [h₁,h₂] at hm
  have hz : Hats.height x.1.1 ∈
      Icc (rat (positionAt g B l u).z.a:ℝ) (rat (positionAt g B l u).z.b:ℝ) := by
    simp only [rat_eq]
    change (positionAt g B l u).z.interval.Holds _
    rw [positionAt,hv']
    exact hv.z
  have e : x = northTag x.1.1 :=
    (B.sector.tag_eq _ hx.1.1).trans (by change tag B.ring.C.straight B.ring.b _ = _; rw [h₁,h₂]; rfl)
  dsimp only
  refine le_trans (Floe.northern (toll_nn r g (directions B) l u (directions B).flag)
    (toll_nn r g (directions B) l u (!(directions B).flag)) d.one d.top d.lower
    (show 0 ≤ Hats.height x.1.1 from abs_nonneg _) hz l u _) ?_
  rw [congrArg Q.f e,congrArg (bill mark (vector p)) e]
  refine sub_le_sub hq ?_
  rw [mul_left_comm _ (q:ℝ)]
  exact mul_le_mul_of_nonneg_left (settle_price hm hx.1.2 hp hz.1) (Rat.cast_nonneg.mpr d.pos.le)

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
