import N18.Radial.ChartTinyArchAzimuth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def positionAt (g : Base) (B : Panel) (l u : ℚ) := sweepAt g (directions B) l u
def meters (g : Base) (B : Panel) (l u : ℚ) := exposure Native.table g (directions B) l u

def billable (B : Panel) (P : Position) : Vector :=
  P.roof Native.table (directions B)

theorem billable_nn (B : Panel) (P : Position) (i : KeyId) : 0 ≤ billable B P i := by
  rw [billable,Position.roof,TinyNative.Delta.crest]
  split
  · rw [TinyNative.Cap.crest]
    split
    · exact le_max_left _ _
    exact le_rfl
  exact le_rfl

theorem billed (g : Base) (B : Panel) (l u : ℚ) :
    meters g B l u = make (billable B (positionAt g B l u)) (positionAt g B l u).weights
      (TinyNative.Delta.amounts (ratios (positionAt g B l u).f (positionAt g B l u).z) (TinyNative.Delta.arc B.n B.j) g.ik (u-l)) := by
  rw [meters,exposure,Position.mask,Native.stash_eq]
  rfl

theorem meter_cap (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :
    (meters g B l u).cap i =
      billable B (positionAt g B l u) i.1 * (TinyNative.Delta.amounts
        (ratios (positionAt g B l u).f (positionAt g B l u).z) (TinyNative.Delta.arc B.n B.j) g.ik (u-l)).get i.2.2 := by
  rw [billed,Envelope.cap,make,collected (billable_nn B _)]

theorem meter_nn (g : Base) (B : Panel) (l u : ℚ) (i : Axis) : 0 ≤ (meters g B l u).cap i := by
  rw [meter_cap]
  exact mul_nonneg (billable_nn ..) (amount_nn ..)

theorem billed_ok {g : Base} {T : Tilt} (h : Setup g T) {B : Panel} (hb : B.good)
    {l u : ℚ} {x : Table} (hx : x ∈ (panel T B l u).cut 1) :
    Encloses (meters g B l u) B.ring.C.straight B.ring.b x.1.1 ∧
      ∀ i, Bank.hat i B.ring.C.straight B.ring.b (Hats.height x.1.1) ≤
        billable B (positionAt g B l u) i := by
  rw [billed]
  have he (C : Circle) : (Native.kind C).straight = C.straight := by cases C <;> rfl
  simp only [billable,Position.roof,directions,he]
  have hg := sight h hb hx.1.1
  have f := projected h B l u
  have hz : Hats.height x.1.1 ∈
      Icc (rat (positionAt g B l u).z.a:ℝ) (rat (positionAt g B l u).z.b:ℝ) := by
    simp only [rat_eq]
    change (positionAt g B l u).z.interval.Holds _
    rw [positionAt,f.z]
    exact hg.z
  exact ⟨encloses hz _ (f.weights hg hx.1.2) _,roof hz⟩

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
