import N18.Radial.ChartTinyArchFjordPartner

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

def width (g : Base) (l u : ℚ) := Fjord.stretch g*(u-l)

def baseCap (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :=
  let Y := positionAt g B l (Fjord.stretch g*u)
  billable B Y i.1 *
    (TinyNative.Delta.amounts (ratios Y.f Y.z) (TinyNative.Delta.arc B.n B.j) g.ik (width g l u)).get i.2.2

def refined (g : Base) (B : Panel) (l u : ℚ) (j : Fin 3) :=
  let Y := positionAt g B l (Fjord.stretch g*u)
  (Glint.amounts (Glint.ratios Y.f Y.z) (Glint.tune Y.weights) (TinyNative.Delta.arc B.n B.j) g.ik
    (width g l u)).get j

def allowance (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :=
  let Y := positionAt g B l (Fjord.stretch g*u)
  billable B Y i.1 * rat (Quick.up (refined g B l u i.2.2))

def aligned (g : Base) (B : Panel) (l u : ℚ) :=
  let Y := positionAt g B l (Fjord.stretch g*u)
  let e := Y.mask Native.table g (directions B) 0 (width g l u)
  { e with mass := Vector.ofFn fun j => min (e.mass.get j) (rat (Quick.up (refined g B l u j))) }

theorem cap_min (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :
    (aligned g B l u).cap i = min (baseCap g B l u i) (allowance g B l u i) := by
  let Y := positionAt g B l (Fjord.stretch g*u)
  have e : Envelope.height (Y.mask Native.table g (directions B) 0 (width g l u)).caps i.1 =
      billable B Y i.1 := by
    rw [Position.mask,Native.stash_eq]
    exact collected (billable_nn B Y) _
  unfold Y at e
  simp only [aligned,Envelope.cap,Native.get_ofFn,e,allowance,baseCap]
  rw [mul_min_of_nonneg _ _ (billable_nn ..),Position.mask,sub_zero]
  rfl

theorem refined_eq (g : Base) (B : Panel) (l u : ℚ) (j : Fin 3) :
    let Y := positionAt g B l (Fjord.stretch g*u)
    let r := Glint.ratios Y.f Y.z
    let q := Glint.tune Y.weights
    refined g B l u j = Glint.weight r q j *
      (TinyNative.Delta.amounts (Glint.source r q j) (TinyNative.Delta.arc B.n B.j) g.ik (width g l u)).get (Glint.index r j) := by
  simp only [refined,Glint.amounts,TinyNative.Delta.amounts,Native.get_ofFn]

theorem base_nn (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :
    0 ≤ baseCap g B l u i := mul_nonneg (billable_nn ..) (amount_nn ..)

theorem aligned_nn (g : Base) (B : Panel) (l u : ℚ) (i : Axis) :
    0 ≤ (aligned g B l u).cap i := by
  rw [cap_min]
  refine le_min (base_nn ..) (mul_nonneg (billable_nn ..) (le_trans ?_ (Fleet.le_up _)))
  rw [refined_eq]
  exact mul_nonneg (Glow.weight_pos _ _ (Glow.tune_pos _) _).le (amount_nn ..)

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
