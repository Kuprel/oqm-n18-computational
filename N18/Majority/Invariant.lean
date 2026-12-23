import N18.Majority.Averages

/-! # A reflection-symmetric invariant mean on the line -/
noncomputable section
namespace N18.Majority
open Means

structure Mean (α : Type) where
  apply : (α → ℝ) →ₗ[ℝ] ℝ
  norm : ∀ c, apply (fun _ => c) = c
  pos : ∀ f, Limited f → (∀ x, 0 ≤ f x) → 0 ≤ apply f

instance {α : Type} : CoeFun (Mean α) (fun _ => (α → ℝ) → ℝ) :=
  ⟨fun m => m.apply⟩

namespace Mean
variable {α : Type} (m : Mean α)

@[simp] theorem fixed (a : ℝ) : m (fun _ => a) = a := m.norm _
theorem add (f g : α → ℝ) : m (fun x => f x+g x) = m f+m g := m.apply.map_add f g
theorem sub (f g : α → ℝ) : m (fun x => f x-g x) = m f-m g := m.apply.map_sub f g
theorem neg (f : α → ℝ) : m (fun x => -f x) = -m f := m.apply.map_neg f
theorem mul (c : ℝ) (f : α → ℝ) : m (fun x => c*f x) = c*m f := m.apply.map_smul c f
theorem right (f : α → ℝ) (c : ℝ) : m (fun x => f x*c) = m f*c := by
  simp only [mul_comm _ c,m.mul]
theorem div (f : α → ℝ) (c : ℝ) : m (fun x => f x/c) = m f/c := by
  simp only [div_eq_mul_inv,m.right]
theorem sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  simpa only [← Finset.sum_apply] using map_sum m.apply f s
theorem mono {f g : α → ℝ} (a : Limited f) (b : Limited g) (h : ∀ x, f x ≤ g x) : m f ≤ m g := by
  have hn := m.pos _ (b.sub a) fun x => sub_nonneg.mpr (h x)
  rwa [show m.apply (fun x => g x-f x) = m g-m f from m.sub g f,sub_nonneg] at hn
theorem bound {f : α → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) : |m f| ≤ a := by
  have hf : Limited f := ⟨a,h⟩
  rw [abs_le]
  constructor
  · simpa using m.mono (Limited.const (-a)) hf fun x => (abs_le.mp (h x)).1
  · simpa using m.mono hf (Limited.const a) fun x => (abs_le.mp (h x)).2
end Mean

structure Uniform extends Mean ℝ where
  shift : ∀ (f : Space), Limited f → ∀ a, apply (fun x => f (x+a)) = apply f
  reflect : ∀ (f : Space), apply (fun x => f (-x)) = apply f

namespace Means
variable (L : Space →ₗ[ℝ] ℝ)
  (hn : ∀ c, L (fun _ => c) = c)
  (hp : ∀ f, Limited f → EventuallyPositive f → 0 ≤ L f)

include hn hp in
theorem shift_le {f : Space} (hf : Limited f) (a : ℝ) : L f ≤ L (fun x => f (x+a)) := by
  by_contra! h
  let e := (L f-L (fun x => f (x+a)))/2
  have he : 0 < e := half_pos (sub_pos.mpr h)
  have hk := hp _ (((Limited.const e).add (hf.pre (fun x => x+a))).sub hf)
    (translate_ep hf a he)
  change 0 ≤ L (((fun _ => e) + (fun x => f (x+a)) : Space)-f) at hk
  rw [map_sub,map_add,hn] at hk
  unfold e at hk
  linarith only [h,hk]

include hn hp in
theorem invariant {f : Space} (hf : Limited f) (a : ℝ) : L (fun x => f (x+a)) = L f := by
  refine le_antisymm ?_ (shift_le L hn hp hf a)
  simpa using shift_le L hn hp (hf.pre fun x => x+a) (-a)

def symmMap : Space →ₗ[ℝ] ℝ where
  toFun f := (L f + L (fun x => f (-x)))/2
  map_add' f g := by
    change (L (f+g) + L ((fun x => f (-x)) + (fun x => g (-x))))/2 = _
    rw [map_add,map_add]
    ring
  map_smul' c f := by
    change (L (c • f) + L (c • (fun x => f (-x))))/2 = _
    rw [map_smul,map_smul]
    simp only [smul_eq_mul,RingHom.id_apply]
    ring

theorem uniform_exists : Nonempty Uniform := by
  obtain ⟨L,hn,hp⟩ := normalized_cone
  refine ⟨⟨⟨symmMap L,?_,?_⟩,?_,?_⟩⟩
  · intro c
    change (L (fun _ => c)+L (fun _ => c))/2 = c
    rw [hn];ring
  · intro f hf h
    exact div_nonneg (add_nonneg (hp _ hf (ep_of_nonneg h))
      (hp _ (hf.pre fun x => -x) (ep_of_nonneg (fun x => h _)))) (by norm_num)
  · intro f hf a
    change (L (fun x => f (x+a))+L (fun x => f (-x+a)))/2 =
      (L f + L (fun x => f (-x)))/2
    have k := invariant L hn hp (hf.pre (fun x => -x)) (-a)
    simp only [neg_add_rev,neg_neg,add_comm a] at k
    rw [invariant L hn hp hf,k]
  · intro f
    change (L (fun x => f (-x)) + L (fun x => f (- -x)))/2 =
      (L f + L (fun x => f (-x)))/2
    simp only [neg_neg,add_comm]
end Means

def uniform : Uniform := Classical.choice Means.uniform_exists

#print axioms uniform
end N18.Majority
