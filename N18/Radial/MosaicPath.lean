import N18.Radial.MeshWeights

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mosaic

/-- A chain allows overlaps but rejects a gap, including at the two ends. -/
def path {J : Type} (l r : J → ℕ) (ok : J → Bool) (stop : ℕ) : ℕ → List J → Bool
  | _, [] => false
  | x, j :: js => decide (l j ≤ x) && ok j &&
      (decide (stop ≤ r j) || path l r ok stop (r j) js)

theorem path_covers {J : Type} {l r : J → ℕ} {ok : J → Bool} {stop x : ℕ}
    {s : List J} {f : ℕ → ℝ} (hf : Monotone f) {z : ℝ}
    (h : path l r ok stop x s = true) (hz : z ∈ Icc (f x) (f stop)) :
    ∃ j ∈ s, ok j = true ∧ z ∈ Icc (f (l j)) (f (r j)) := by
  induction s generalizing x with
  | nil => simp [path] at h
  | cons j js ih =>
    simp only [path,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases le_total z (f (r j)) with e|e
    · exact ⟨j,List.mem_cons_self,h.1.2,(hf h.1.1).trans hz.1,e⟩
    rcases h.2 with e'|e'
    · exact ⟨j,List.mem_cons_self,h.1.2,(hf h.1.1).trans hz.1,hz.2.trans (hf e')⟩
    obtain ⟨k,hk,hv,ht⟩ := ih e' ⟨e,hz.2⟩
    exact ⟨k,List.mem_cons_of_mem _ hk,hv,ht⟩

theorem between_edges {f : ℕ → ℝ} {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Icc (f 0) (f n)) : ∃ j < n, t ∈ Icc (f j) (f (j+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (f n) t with h|h
    · exact ⟨n,by omega,h,ht.2⟩
    have hp : 0 < n := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at h
      exact h.not_ge ht.1
    obtain ⟨j,hj,hf⟩ := ih hp ⟨ht.1,h.le⟩
    exact ⟨j,by omega,hf⟩

def tiltUnit (x : ℕ) : ℝ := x / 1000000000000
def biasUnit (x : ℕ) : ℝ := x / 10000000000

theorem tilt_mono : Monotone tiltUnit := by
  intro i j h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem bias_mono : Monotone biasUnit := by
  intro i j h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

structure Run where
  start : ℕ
  l : ℕ
  r : ℕ
  n : ℕ

structure Row where
  source : ℕ
  mode : Bool
  a : ℕ
  b : ℕ
  l : ℕ
  r : ℕ
  kind : ℕ
  runs : List Run

/-- Consecutive heights with integer rounding. Near the pole the remaining
distance to the pole is quadratic in the number of steps left. -/
def edge (w : Row) (u : Run) (j : ℕ) : ℕ :=
  if j=0 then w.a else if j=u.n then w.b else
  if w.kind=1 then w.b-(w.b-w.a)*(u.n-j)^2/u.n^2 else
  if w.kind=2 then w.a + ((w.b-w.a)/1000000*j/u.n)*1000000 else
  w.a+(w.b-w.a)*j/u.n

def InCell (w : Row) (u : Run) (j : ℕ) (t c : ℝ) : Prop :=
  t ∈ Icc (tiltUnit (edge w u j)) (tiltUnit (edge w u (j+1))) ∧
  c ∈ Icc (biasUnit u.l) (biasUnit u.r)

theorem select {w : Row} {u : Run} (h : 0 < u.n) {t c : ℝ}
    (ht : t ∈ Icc (tiltUnit w.a) (tiltUnit w.b))
    (hc : c ∈ Icc (biasUnit u.l) (biasUnit u.r)) :
    ∃ j < u.n, InCell w u j t c := by
  have he : t ∈ Icc (tiltUnit (edge w u 0)) (tiltUnit (edge w u u.n)) := by
    simpa [edge,h.ne'] using ht
  obtain ⟨j,hj,ht'⟩ := between_edges (f := fun j => tiltUnit (edge w u j)) h he
  exact ⟨j,hj,ht',hc⟩

end Mosaic
end
end N18.Interpolation.LabelLaw.Ball
