import N18.Majority.Sampling

/-! # Iterated averages used by the rounding rule -/
noncomputable section
namespace N18.Majority
namespace Mean
variable {α β γ : Type}

theorem limited {f : α → β → ℝ} (m : α → Mean β)
    (h : Limited (fun p : α × β => f p.1 p.2)) :
    Limited (fun x => m x (f x)) := by
  obtain ⟨C,k⟩ := h
  exact ⟨C,fun x => (m x).bound fun y => k (x,y)⟩

def bind (a : Mean α) (b : α → Mean β) : Mean β where
  apply := {
    toFun := fun f => a (fun x => b x f)
    map_add' := by
      intro f g
      change a (fun x => b x (f+g)) = a (fun x => b x f) + a (fun x => b x g)
      simp only [map_add,a.add]
    map_smul' := by
      intro c f
      change a (fun x => b x (c • f)) = c * a (fun x => b x f)
      simp only [map_smul,smul_eq_mul,a.mul] }
  norm c := by change a (fun x => b x (fun _ => c)) = c; simp
  pos f h k := by
    change 0 ≤ a (fun x => b x f)
    exact a.pos _ (limited (f:=fun _ => f) b (h.pre Prod.snd)) fun x => (b x).pos _ h k

theorem bind_eq (a : Mean α) (b : α → Mean β) (f : β → ℝ) :
    a.bind b f = a (fun x => b x f) := rfl

def prod (a : Mean α) (b : Mean β) := a.bind fun x => b.map fun y => (x,y)
theorem prod_eq (a : Mean α) (b : Mean β) (f : α × β → ℝ) :
    a.prod b f = a (fun x => b (fun y => f (x,y))) := rfl

def blend (a b : Mean α) : Mean α where
  apply := {
    toFun := fun f => (a f + b f)/2
    map_add' := by intro f g; simp only [map_add];ring
    map_smul' := by intro c f; simp only [map_smul,smul_eq_mul,RingHom.id_apply];ring }
  norm c := by change (a (fun _ => c)+b (fun _ => c))/2 = c; simp
  pos f h k := div_nonneg (add_nonneg (a.pos _ h k) (b.pos _ h k)) (by norm_num)

theorem blend_eq (a b : Mean α) (f : α → ℝ) : a.blend b f = (a f+b f)/2 := rfl

def finite [Fintype α] (w : α → ℝ) (k : ∀ i, 0 ≤ w i) (s : ∑ i, w i = 1) : Mean α where
  apply := {
    toFun := fun f => ∑ i, w i * f i
    map_add' := by intro f g;simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Fintype.sum_congr _ _ fun i => by ring }
  norm c := by
    change ∑ i, w i*c = c
    rw [← Finset.sum_mul,s,one_mul]
  pos f _ h := Finset.sum_nonneg fun i _ => mul_nonneg (k i) (h i)

def equip (α : Type) [Fintype α] [Nonempty α] : Mean α :=
  finite (fun _ : α => 1/(Fintype.card α:ℝ)) (fun _ => by positivity) (by
    have e : (Fintype.card α:ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp)

variable [Fintype α] [Nonempty α]
theorem equip_eq (f : α → ℝ) : equip α f = (∑ i, f i) / Fintype.card α := by
  change ∑ i, 1/(Fintype.card α:ℝ)*f i = _
  rw [← Finset.mul_sum]
  ring

theorem perm (f : α → ℝ) (e : Equiv.Perm α) : equip α (fun x => f (e x)) = equip α f := by
  rw [equip_eq,equip_eq,Equiv.sum_comp e f]

theorem swap (b : Mean β) (f : α → β → ℝ) :
    b (fun y => equip α (fun x => f x y)) = equip α (fun x => b (f x)) := by
  simp only [equip_eq,b.div,b.sum]

#print axioms swap
end Mean
end N18.Majority
