import N18.Radial.ChartLatitudeMeridianLimit
import N18.Radial.ChartTinyArchVaneNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

namespace LatitudeBand
open Arch

def prepare (g : Base) (r : TinyNative.Delta.Rates) (B : Panel) (l u : ℚ) :
    Meridian.Band :=
  ⟨Arch.Directed.pane g B l u,l,u,lead r g (directions B) l u,
    follow r g (directions B) l u,rat g.c.a,rat g.c.b⟩

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
  {B : Panel} {l u : ℚ} {x : Table}

theorem pane_ok (h : Setup g Q.T) (hb : B.good)
    (hn : (directions B).north = true) (hx : x ∈ (panel Q.T B l u).cut 1) :
    Bound (Arch.Directed.pane g B l u) true true x.1.1 := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((north_iff B).mp hn)
  have hm := (billed_ok h hb hx).1
  rw [h₁,h₂] at hm
  constructor
  · rw [show (Arch.Directed.pane g B l u).e = meters g B l u from
      by simp only [Arch.Directed.pane,Vane.sheet,meters,TinyNative.Delta.exposure]]
    exact hm
  · rw [show (Arch.Directed.pane g B l u).y = Vane.longitude (positionAt g B l u) from
      by simp only [Arch.Directed.pane,Vane.sheet,positionAt]]
    exact (projected h B l u).longitude (sight h hb hx.1.1)

theorem billed (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hl : 0 ≤ l)
    (hx : x ∈ (panel Q.T B l u).cut 1) {v w : Axis → ℚ}
    (hp : Q.residual (fun i => (w i:ℝ)) x ≤ bill mark (fun i => (v i:ℝ)) x) :
    Billed (prepare g r B l u) x.1.1 Q.T.c (B.ring.y Q.T x.1.1) v w := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((north_iff B).mp hn)
  have hc : B.ring.C = .axis := by
    cases f : B.ring.C <;> simp [f,Circle.straight] at h₁ ⊢
  have hy : 0 ≤ B.ring.y Q.T x.1.1 :=
    le_trans (Rat.cast_nonneg.mpr hl) hx.1.1.2.1.1
  have hz := full_price h k hx.1.2 (sight h hb hx.1.1) hy
  have e : x = northTag x.1.1 :=
    (B.sector.tag_eq _ hx.1.1).trans (by change tag B.ring.C.straight B.ring.b _ = _; rw [h₁,h₂];rfl)
  rw [hc,h₂,Q.T.north_offset] at hz
  rw [e,Scenario.residual,debit] at hp
  exact hz.trans (sub_le_iff_le_add.mp hp)

theorem thin (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hl : 0 ≤ l)
    (hx : x ∈ (panel Q.T B l u).cut 1) {v w : Axis → ℚ}
    (hp : Q.residual (fun i => (w i:ℝ)) x ≤ bill mark (fun i => (v i:ℝ)) x)
    (s : ℚ) : B.ring.y Q.T x.1.1 ≤
      ((prepare g r B l u).limit Pole.Native.table v w s:ℝ) := by
  exact (billed h k hb hn hl hx hp).limit (pane_ok h hb hn hx) hx.1.2
    (hold_rat (a:=g.c) h.1) (toll_nn r g (directions B) l u (directions B).flag)
    (toll_nn r g (directions B) l u (!(directions B).flag)) hx.1.1.2.1.2 s

end LatitudeBand


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
