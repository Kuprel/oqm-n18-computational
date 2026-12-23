import N18.Majority.Windows

/-! # A physical height belongs to a positive-width segment -/
noncomputable section
namespace N18.Majority
open Harmonic (Mix total)
variable {α : Type} {z : α → ℝ} {R : α → α → Prop} {p q : α}
  {ps xs : List α} {l x : ℝ}

structure Bracket (z : α → ℝ) (R : α → α → Prop) (xs : List α) (l x : ℝ) where
  p : α
  q : α
  left : p ∈ xs
  right : q ∈ xs
  link : R p q
  lo : z p ≤ x
  hi : x < z q
  u : Mix
  blend : u.avg (z p) (z q) = x
  eval : ∀ f, atHeight (windows z l xs) z x f = u.avg (f p) (f q)

theorem Trail.select (h : Trail z R p ps) (hl : l ≤ z p) (hp : z p ≤ x) (hx : x < 1) :
    Nonempty (Bracket z R (p::ps) l x) := by
  induction ps generalizing l p with
  | nil =>
    rw [Trail] at h
    exact False.elim ((not_lt.mpr (h.ge.trans hp)) hx)
  | cons q ps ih =>
    rw [Trail] at h
    have before := zero_cell_after hp hl
    have h₀ : rising l (z p) x = 0 := by rw [rising,before,mul_zero,zero_div]
    rcases lt_or_ge x (z q) with hq|hq
    · have hn := hp.trans_lt hq
      have e : cell (z p) (z q) x = 1 := by rw [cell_eq h.1,if_pos ⟨hp,hq⟩]
      obtain ⟨a,b,c⟩ := ramp_bounds h.1 x
      let u : Mix := ⟨_,_,a,b,c.trans e⟩
      refine ⟨⟨p,q,by simp,by simp,h.2.1 hn,hp,hq,u,?_,?_⟩⟩
      · change falling (z p) (z q) x*z p + rising (z p) (z q) x*z q = x
        rw [falling,rising,e]
        have hh := sub_pos.mpr hn
        field_simp
        ring
      · intro f
        have k := h.2.2.early hq f (z p)
        unfold atHeight at k ⊢
        rw [windows,Harmonic.total_cons,k]
        simp only [Window.coefficient,h₀,zero_add]
        rfl
    · obtain ⟨w⟩ := ih h.2.2 h.1 hq
      refine ⟨⟨w.p,w.q,List.mem_cons_of_mem _ w.left,List.mem_cons_of_mem _ w.right,
        w.link,w.lo,w.hi,w.u,w.blend,?_⟩⟩
      intro f
      rw [← w.eval]
      have h₁ : falling (z p) (z q) x = 0 := by
        rw [falling,zero_cell_after hq h.1,mul_zero,zero_div]
      rw [windows,atHeight,Harmonic.total_cons]
      simp only [Window.coefficient,h₀,h₁,zero_add,zero_mul]
      rfl

theorem Covering.window (h : Covering z R xs) {w : Window α}
    (hw : w ∈ windows z 0 xs) : w.Ok z := by
  obtain ⟨p,ps,rfl,hp,h⟩ := h
  exact h.window le_rfl hp.ge hw

theorem Covering.select (h : Covering z R xs) (hx : 0 ≤ x) (hk : x < 1) :
    Nonempty (Bracket z R xs 0 x) := by
  obtain ⟨p,ps,rfl,hp,h⟩ := h
  exact h.select hp.ge (hp.le.trans hx) hk

def Covering.segment (h : Covering z R xs) (hx : 0 ≤ x) (hk : x < 1) :=
  Classical.choice (h.select hx hk)

#print axioms Covering.select
end N18.Majority
