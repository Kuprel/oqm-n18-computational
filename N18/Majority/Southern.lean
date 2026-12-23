import N18.Majority.Settled

/-! # Integrating the physical southern demand over all heights -/
noncomputable section
namespace N18.Majority
open Wheel
open Harmonic (Dir Mix)

variable {m n : ℕ} {a : Design m n} {c s t u x : ℝ}
  {o : Corridor a c s} (w : Observation o t u) {f : Selection}

def Design.bySlice (a : Design m n) (g : (x : ℝ) → Slice a x → ℝ) (x : ℝ) :=
  if h : 0 ≤ x ∧ x < 1 then g x (a.slice h) else 0

theorem Design.bySlice_eq (a : Design m n) (g : (x : ℝ) → Slice a x → ℝ) (h : 0 ≤ x ∧ x < 1) :
    a.bySlice g x = g x (a.slice h) := dif_pos h

theorem Design.bySlice_add (a : Design m n) (g k : (x : ℝ) → Slice a x → ℝ) :
    height (a.bySlice fun x b => g x b+k x b) = height (a.bySlice g)+height (a.bySlice k) := by
  rw [← height.add]
  exact height_congr fun _ h j => by simp only [a.bySlice_eq _ ⟨h,j⟩]

variable [NeZero n]

def Slice.part (b : Slice a x) (w : Observation o t u) (f : Selection) :=
  1/3 * orbit n (fun q => b.marginal w q f)

theorem Slice.part_pos (b : Slice a x) (w : Observation o t u) (hf : f.Ok) :
    0 ≤ b.part w f :=
  mul_nonneg (by norm_num) ((orbit n).pos _ (b.limited_mass w hf)
    fun q => add_nonneg (b.nonnegative w q hf true) (b.nonnegative w q hf false))

namespace Observation
def southPart (f : Selection) := a.bySlice fun _ b => b.part w f
def southMass (f : Selection) := height (w.southPart f)

theorem south_upper (hf : f.Ok) :
    w.southMass f ≤ w.avg (fun v d => due (a.listF v d f)) := by
  refine le_trans ?_ (w.monotone (f:=fun v d => height (a.southCost v d f)) ?_)
  · rw [w.commute height (fun v d => a.southCost v d f)]
    have hr := (w.limited _ (fun v d _ => a.southCost_limited v d hf)).pre Int.fract
    have h (x : ℝ) (hx : 0 ≤ x) (hk : x < 1) :
        w.southPart f x ≤ w.avg (fun v d => a.southCost v d f x) := by
      rw [southPart,a.bySlice_eq _ ⟨hx,hk⟩]
      exact (a.slice ⟨hx,hk⟩).settled w hf
    refine height_mono_on (Limited.sandwich hr ?_ ?_) hr h
    · intro x
      have e := And.intro (Int.fract_nonneg x) (Int.fract_lt_one x)
      rw [southPart,a.bySlice_eq _ e]
      exact (a.slice e).part_pos w hf
    · exact fun x => h _ (Int.fract_nonneg x) (Int.fract_lt_one x)
  · intro v d h
    have k := w.at_corner h
    exact (a.chargeF k.model.sane (inclined k.tilt).1 hf).ge

variable [NeZero m]
theorem exterior_upper (hf : f.Ok) :
    northMass c s t u f.north + w.southMass f ≤ w.avg (fun v d => a.cost v d f) := by
  simp only [Design.cost,w.add]
  exact add_le_add (w.north_upper hf) (w.south_upper hf)

#print axioms exterior_upper
end Observation
end N18.Majority
