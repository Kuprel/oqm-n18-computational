import N18.Radial.ChartMidMeridianTravelFee

namespace N18.Radial.TinyNative.Delta.Meridian.Travel
open Shifted Quick Fast
open N18.Radial.TinyNative.Delta.Meridian.Basis (floor_eq rat_eq scaled_rat)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos radix_q)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem moments_eq (P : Position) (a : Arc) (l : ℚ) :
    Meridian.Basis.values (full P.f P a (encode l)) = moments P a Word.one l := by
  have e (i : ℤ) : rat (max 0 i) = max 0 (rat i) := by
    rw [rat_mono.map_max,rat_zero]
  simp only [Meridian.Basis.values,full,get_ofFn,Meridian.Basis.full,e,moments,amounts]

theorem filled (H : Outline.Family) (b : BandData) (P : Position) (l u : ℚ)
    (c : Shifted.Charge) (n : ℕ) :
    Meridian.Basis.fill
      (Outline.sample (Outline.line H b.k.straight b.b) (rat P.z.a) (rat P.z.b))
      P.angle (Vane.longitude P) (Table.fee c u)
      ((2:ℤ)^n) (full P.f P b.a (encode (u-l))) =
    Table.fill ⟨⟨Span.pane H b P,u,1/2^n,c⟩,moments P b.a Word.one (u-l)⟩ := by
  let m := full P.f P b.a (encode (u-l))
  have hm (j : Fin 3) : 0 ≤ m.get j := by
    simp only [m,full,get_ofFn,Meridian.Basis.full]
    exact le_max_left ..
  rw [Meridian.Basis.fill_eq _ _ _ c u _ m (by positivity) hm,Table.fill_eq]
  unfold Meridian.Basis.panel
  rw [Int.cast_pow,Int.cast_ofNat]
  unfold m
  rw [moments_eq]
  rfl

theorem sample_eq (H : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (B : Cell)
    (P : Position) (w : Word → Word) (n : ℕ) (h : ℚ) :
    (if 0 ≤ (P.raw.flip B.e).b ∧ 0 ≤ (B.available g P).b ∧ (B.available g P).a ≤ (encode h).b then
      let t := fun _ : Unit =>
        quote r g pair B.p.b.k (B.original g P) P.z (!B.p.b.flag) (!B.a)
      let c := fee (Shifted.den g B.a) (w P.z) (Ticks.scaled B.p.l)
        (-Ticks.scaled (-B.p.u)) (B.shift g P).a t
      let cs := Outline.sample (Outline.line H B.p.b.k.straight B.p.b.b) (rat P.z.a) (rat P.z.b)
      some (Meridian.Basis.fill cs P.angle (Vane.longitude P) c ((2:ℤ)^n)
        (full P.f P B.p.b.a (encode (B.p.u-B.p.l))))
    else none) =
    (if B.possible g P h then
      let A : Panel := ⟨Span.pane H B.p.b P,B.p.u,1/2^n,Span.charge g r pair w B P⟩
      some (Table.fill ⟨A,moments P B.p.b.a Word.one (B.p.u-B.p.l)⟩)
    else none) := by
  simp only [fee_eq,Cell.possible,decide_eq_true_eq,Span.charge,filled]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.Travel
