import N18.Harmonic.Scales

/-!
# Splitting a grid distribution by levels

For a test function taking values in [0,1], record both the ordinary
feature mass and the mass multiplied by that function. Each level carries
a lower bound on the former. The second mass pays for the demand.
-/
noncomputable section
namespace N18.Harmonic

variable {L I : Type} [Fintype L] [Fintype I]

def Alloc (h lo : L → I → ℝ) (m g : I → ℝ) (bill : ℝ) : Prop :=
  ∃ v w : L → I → ℝ,
    (∀ l i, lo l i ≤ v l i) ∧
    (∀ l i, 0 ≤ w l i) ∧ (∀ l i, w l i ≤ v l i) ∧
    (∀ i, ∑ l, v l i = m i) ∧ (∀ i, ∑ l, w l i = g i) ∧
    bill ≤ ∑ l, ∑ i, h l i * w l i

namespace Alloc
variable {h h' lo lo' : L → I → ℝ} {m m' g g' : I → ℝ} {b b' : ℝ}

theorem zero (h : L → I → ℝ) : Alloc h 0 0 0 0 := by
  refine ⟨0,0,?_⟩
  simp

theorem add (a : Alloc h lo m g b) (a' : Alloc h lo' m' g' b') :
    Alloc h (lo+lo') (m+m') (g+g') (b+b') := by
  obtain ⟨v,w,l,p,q,t,u,r⟩ := a
  obtain ⟨v',w',l',p',q',t',u',r'⟩ := a'
  refine ⟨v+v',w+w',fun k i => add_le_add (l k i) (l' k i),
    fun k i => add_nonneg (p k i) (p' k i),fun k i => add_le_add (q k i) (q' k i),?_,?_,?_⟩
  · simp only [Pi.add_apply,Finset.sum_add_distrib,t,t',implies_true]
  · simp only [Pi.add_apply,Finset.sum_add_distrib,u,u',implies_true]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    exact add_le_add r r'

theorem weaken (a : Alloc h lo m g b) (hl : ∀ l i, lo' l i ≤ lo l i)
    (hh : ∀ l i, h l i ≤ h' l i) (hb : b' ≤ b) : Alloc h' lo' m g b' := by
  obtain ⟨v,w,l,p,q,t,u,r⟩ := a
  refine ⟨v,w,fun k i => (hl k i).trans (l k i),p,q,t,u,(hb.trans r).trans ?_⟩
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hh k i) (p k i)

theorem lower (a : Alloc h lo m g b) (hl : ∀ l i, lo' l i ≤ lo l i) :
    Alloc h lo' m g b := a.weaken hl (fun _ _ => le_rfl) le_rfl

theorem charge (a : Alloc h lo m g b) (hb : b' ≤ b) :
    Alloc h lo m g b' := a.weaken (fun _ _ => le_rfl) (fun _ _ => le_rfl) hb

theorem scale (a : Alloc h lo m g b) {x : ℝ} (hx : 0 ≤ x) :
    Alloc h (fun k i => lo k i*x) (fun i => m i*x) (fun i => g i*x) (b*x) := by
  obtain ⟨v,w,l,p,q,t,u,r⟩ := a
  refine ⟨fun k i => v k i*x,fun k i => w k i*x,
    fun k i => mul_le_mul_of_nonneg_right (l k i) hx,fun k i => mul_nonneg (p k i) hx,
    fun k i => mul_le_mul_of_nonneg_right (q k i) hx,?_,?_,?_⟩
  · simp only [← Finset.sum_mul,t,implies_true]
  · simp only [← Finset.sum_mul,u,implies_true]
  · simp only [← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right r hx

theorem atom [DecidableEq L] (h : L → I → ℝ) (k : L) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Alloc h (fun j i => if j = k then f i else 0) f (fun i => f i*x)
      ((∑ i, h k i * f i)*x) := by
  refine ⟨fun j i => if j = k then f i else 0,fun j i => if j = k then f i*x else 0,
    fun _ _ => le_rfl,?_,?_,?_,?_,?_⟩
  · intro j i
    dsimp only
    split
    · exact mul_nonneg (hf i) hx
    · exact le_rfl
  · intro j i
    dsimp only
    split
    · exact mul_le_of_le_one_right (hf i) hx'
    · exact le_rfl
  · simp
  · simp
  · rw [Finset.sum_eq_single k]
    · simp [Finset.sum_mul,mul_assoc]
    · intro j _ hj
      simp [hj]
    · simp


theorem pair [DecidableEq L] (h : L → I → ℝ) (j k : L) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {b : ℝ} (hb : b ≤ r*(∑ i, h j i*f i) + (1-r)*(∑ i, h k i*f i)) :
    Alloc h (fun l i => (if l = j then f i*r else 0) + (if l = k then f i*(1-r) else 0))
      f (fun i => f i*x) (b*x) := by
  have a := ((atom h j hf hx hx').scale hr).add
    ((atom h k hf hx hx').scale (sub_nonneg.mpr hr'))
  have e1 : ((fun i => f i*r)+(fun i => f i*(1-r)) : I → ℝ) = f := by
    funext i
    rw [Pi.add_apply]
    ring
  have e2 : ((fun i => f i*x*r)+(fun i => f i*x*(1-r)) : I → ℝ) = (fun i => f i*x) := by
    funext i
    rw [Pi.add_apply]
    ring
  rw [e1,e2] at a
  refine (a.charge ?_).lower ?_
  · exact (mul_le_mul_of_nonneg_right hb hx).trans_eq (by ring)
  · intro l i
    simp only [Pi.add_apply,ite_mul,zero_mul,le_refl]

end Alloc
end N18.Harmonic
