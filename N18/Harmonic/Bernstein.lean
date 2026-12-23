import N18.Harmonic.Tree

/-!
# The quadratic sign test

On [l,h] the sign is fixed if the endpoint values and the middle
Bernstein coefficient all have this sign. Otherwise descend into the
two children. Thus no numerical root finder occurs in the proof.
-/
namespace N18.Harmonic.Tiny

theorem bernstein (p : Poly) (l h x : Int) :
    (h-l)^2*p.eval x = (h-x)^2*p.eval l + (x-l)^2*p.eval h +
      (h-x)*(x-l)*(p.eval l+p.eval h-p.c*((h-l)*(h-l))) := by
  unfold Poly.eval
  ring

theorem bernstein_pos (p : Poly) {l h x : Int} (hl : l ≤ x) (hh : x ≤ h)
    (u : 0 ≤ p.eval l) (v : 0 ≤ p.eval h)
    (w : p.c ≤ 0 ∨ p.c*((h-l)*(h-l)) ≤ p.eval l+p.eval h) :
    0 ≤ p.eval x := by
  rcases eq_or_lt_of_le (hl.trans hh) with he|hlt
  · rwa [show x = l by omega]
  have hw : 0 ≤ p.eval l+p.eval h-p.c*((h-l)*(h-l)) := by
    rcases w with w|w
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg w (mul_self_nonneg _)).trans
        (add_nonneg u v))
    · exact sub_nonneg.mpr w
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr hlt) 2)
  rw [bernstein p l h x]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) u) (mul_nonneg (sq_nonneg _) v))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)) hw)

theorem bernstein_neg (p : Poly) {l h x : Int} (hl : l ≤ x) (hh : x ≤ h)
    (u : p.eval l ≤ 0) (v : p.eval h ≤ 0)
    (w : 0 ≤ p.c ∨ p.eval l+p.eval h ≤ p.c*((h-l)*(h-l))) :
    p.eval x ≤ 0 := by
  rcases eq_or_lt_of_le (hl.trans hh) with he|hlt
  · rwa [show x = l by omega]
  have hw : p.eval l+p.eval h-p.c*((h-l)*(h-l)) ≤ 0 := by
    rcases w with w|w
    · exact sub_nonpos.mpr ((add_nonpos u v).trans (mul_nonneg w (mul_self_nonneg _)))
    · exact sub_nonpos.mpr w
  apply nonpos_of_mul_nonpos_right _ (pow_pos (sub_pos.mpr hlt) 2)
  rw [bernstein p l h x]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) u)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) v))
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)) hw)

theorem positive_eq (p : Poly) {t : Tree} (ht : t.Valid) :
    positive p t = isum t.rays (fun r => max 0 (p.eval (X r))) := by
  induction t with
  | leaf r => simp [positive,Tree.rays,isum]
  | node s l r ih jh =>
    have h₀ : s.span = (s.high-s.low)*(s.high-s.low) := by
      have h : s = l.stats.plus r.stats := ht.1
      rw [h];rfl
    rw [positive]
    split
    · rename_i h
      rw [h₀] at h
      have he : 0 = isum (Tree.node s l r).rays (fun _ => 0) := by simp [isum]
      refine he.trans (isum_congr _ ?_)
      intro z hz
      obtain ⟨a,b⟩ := Tree.interval (t := .node s l r) ht hz
      exact (max_eq_left (bernstein_neg p a b h.1 h.2.1 h.2.2)).symm
    · split
      · rename_i h
        rw [h₀] at h
        refine (Tree.apply_eq (t := .node s l r) ht p).trans (isum_congr _ ?_)
        intro z hz
        obtain ⟨a,b⟩ := Tree.interval (t := .node s l r) ht hz
        exact (max_eq_right (bernstein_pos p a b h.1 h.2.1 h.2.2)).symm
      · rw [Tree.rays,isum_append,ih ht.2.1,jh ht.2.2]

end N18.Harmonic.Tiny
