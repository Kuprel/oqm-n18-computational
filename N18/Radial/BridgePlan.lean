import N18.Radial.FieldsOuter
import N18.Radial.OuterData
import N18.Radial.WaveGrid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Records

namespace Bridge

def finish (_ : Direction) : Profile := makeProfile outer_transforms outer_fields
def t (p : ℝ) := (2*p-1)/(7/100)

theorem parameter (p : ℝ) :
    p = blend (t p) (1/2) (107/200) := by unfold blend t;ring

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)

include h hq in
theorem bounds : 0 ≤ t p ∧ t p ≤ 1 := by
  unfold t
  constructor <;> linarith

theorem strict (hq : p ≤ 107/200) : p < 1 := by linarith

def prep (u : Direction) (a : Bool) :=
  mixedPrep h (strict hq) (preparation start) (preparation finish)
    (1/2) (107/200) (t p) u a

theorem prep_int (u : Direction) (a : Bool) :
    Integrable (prep h hq u a) (both uniform) :=
  mixedPrep_int h (strict hq) (preparation start) (preparation finish) (1/2) (107/200) (t p) u a

def needed (u : Direction) (x : Table) :=
  split (prep h hq u true) x + split (prep h hq u false) x

theorem needed_int (u : Direction) : Integrable (needed h hq u) tableLaw :=
  (split_integrable (prep_int h hq u true)).add (split_integrable (prep_int h hq u false))

theorem normalized (u : Direction) : (∫ x, needed h hq u x ∂tableLaw) = 1 := by
  have i := bounds h hq
  have hi (a) : Integrable (split (prep h hq u a)) tableLaw :=
    split_integrable (prep_int h hq u a)
  have he (a) : (∫ x, split (prep h hq u a) x ∂tableLaw) = prior p u a := by
    rw [tableLaw,split_mass (prep_int h hq u a)]
    exact mixedPrep_mass h (strict hq) (preparation start) (preparation finish)
      (1/2) (107/200) (t p) (parameter p) le_rfl (by norm_num)
      (by norm_num) (by norm_num) i.1 i.2 responses _ _
  unfold needed
  rw [integral_add (hi true) (hi false),he,he,prior_add]

open N18.Interpolation.LabelLaw.Ball.Offers

def right : Pair → ℝ := density false outerPairs
def plan (p : ℝ) (x : Pair) := blend (t p) (left x) (right x)

theorem right_law : Offers.normalized right := of_check false outer_check

include h hq in
theorem plan_law : Offers.normalized (plan p) := by
  obtain ⟨a,b,c⟩ := left_law
  obtain ⟨d,e,f⟩ := right_law
  obtain ⟨hx,hy⟩ := bounds h hq
  refine ⟨(a.const_mul (1-t p)).add (d.const_mul (t p)),?_,?_⟩
  · filter_upwards [b,e] with x hx' hy'
    exact blend_nonneg hx hy hx' hy'
  · unfold plan blend
    rw [integral_add (a.const_mul _) (d.const_mul _),integral_const_mul,integral_const_mul,c,f]
    ring

def Cuts : Prop :=
  ∀ u, ∀ A : Set Table, MeasurableSet A →
    (∫ x in A ×ˢ A, plan p x ∂reference) ≤ ∫ x in A, needed h hq u x ∂tableLaw

theorem spin_of_cuts (hc : Cuts h hq) : OneBit p := by
  obtain ⟨a,b⟩ := bounds h hq
  exact of_pure h (strict hq) (preparation start) (preparation finish)
    (1/2) (107/200) (t p) left right (parameter p) le_rfl (by norm_num) (by norm_num)
    (by norm_num) a b left_law.1 right_law.1 left_law.2.1 right_law.2.1
    left_law.2.2 right_law.2.2 responses hc

theorem projective_of_cuts (hc : Cuts h hq) : Quantum.ProjectiveOneBit p :=
  Quantum.all_projective (by linarith) (by linarith) (spin_of_cuts h hq hc)

end Bridge

end
end N18.Interpolation.LabelLaw.Ball
