import N18.Harmonic.Bernstein

/-!
# The upper envelope on the longitude grid
-/
namespace N18.Harmonic.Tiny

def height (c : Lines) (x : Int) :=
  max (max (max 0 (c.pos.eval x)) (c.mid.eval x)) (c.neg.eval x)

theorem better_eval (x : Int) (a b : Mono) :
    (better x a b).eval x = max (a.eval x) (b.eval x) := by
  unfold better
  split
  · exact (max_eq_right (by omega)).symm
  · exact (max_eq_left (by omega)).symm

theorem best_eval (c : Lines) (x : Int) : (best c x).eval x = height c x := by
  unfold best height
  rw [better_eval,better_eval,better_eval]
  simp [Mono.eval]

theorem mono_compare (a b : Mono) {l h x : Int} (hl : l ≤ x) (hh : x ≤ h)
    (u : a.eval l ≤ b.eval l) (v : a.eval h ≤ b.eval h) : a.eval x ≤ b.eval x := by
  rcases eq_or_lt_of_le (hl.trans hh) with he|hlt
  · rwa [show x = l by omega]
  have w := add_le_add (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hh))
    (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hl))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  unfold Mono.eval at *
  linarith only [w]

theorem better_upper (x y : Int) (a b : Mono) :
    (better x a b).eval y ≤ max (a.eval y) (b.eval y) := by
  unfold better
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem best_le (c : Lines) (x y : Int) : (best c x).eval y ≤ height c y := by
  unfold height best
  refine (better_upper ..).trans (max_le_max ?_ le_rfl)
  refine (better_upper ..).trans (max_le_max ?_ le_rfl)
  refine (better_upper ..).trans (max_le_max ?_ le_rfl)
  simp [Mono.eval]

theorem best_span (c : Lines) {l h x : Int} (hl : l ≤ x) (hh : x ≤ h)
    (e : (best c h).eval h ≤ (best c l).eval h) :
    (best c l).eval x = height c x := by
  refine le_antisymm (best_le c l x) ?_
  rw [← best_eval c x]
  refine mono_compare _ _ hl hh ?_ ?_
  · rw [best_eval]
    exact best_le c x l
  · rw [best_eval] at e
    exact (best_le c x h).trans e

def safePiece (c : Lines) (p : Piece) : Prop :=
  p.tree.Valid ∧ ∀ r ∈ p.tree.rays, p.line.eval (X r) = height c (X r)

def merge (ps : List Piece) := ps.flatMap (fun p => p.tree.rays)

theorem tack_ok {c : Lines} {p : Mono} {t : Tree} {ps : List Piece}
    (h : safePiece c ⟨p,t⟩) (hs : ∀ s ∈ ps, safePiece c s) :
    (∀ s ∈ tack p t ps, safePiece c s) ∧ merge (tack p t ps) = t.rays ++ merge ps := by
  cases ps with
  | nil => simp [tack,merge,h]
  | cons s ss =>
    rw [tack]
    split
    · rename_i e
      have h₁ := hs s (by simp)
      refine ⟨?_,by simp [merge,link_rays,List.append_assoc]⟩
      intro a ha
      rcases List.mem_cons.mp ha with he|ha
      · subst a
        refine ⟨link_ok h.1 h₁.1,?_⟩
        intro r hr
        rcases List.mem_append.mp hr with u|v
        · exact h.2 r u
        · exact e.symm ▸ h₁.2 r v
      · exact hs a (List.mem_cons_of_mem _ ha)
    · refine ⟨?_,by simp [merge]⟩
      intro a ha
      rcases List.mem_cons.mp ha with he|ha
      · exact he.symm ▸ h
      · exact hs a ha


theorem form_ok (c : Lines) {t : Tree} (ht : t.Valid) {ps : List Piece}
    (hs : ∀ s ∈ ps, safePiece c s) :
    (∀ s ∈ form c t ps, safePiece c s) ∧ merge (form c t ps) = t.rays ++ merge ps := by
  induction t generalizing ps with
  | leaf r =>
    rw [form]
    refine tack_ok ⟨trivial,?_⟩ hs
    intro z hz
    change z ∈ [r] at hz
    rw [List.mem_singleton] at hz
    subst z
    exact best_eval c _
  | node s l r ih jh =>
    rw [form]
    split
    · rename_i h
      refine tack_ok ⟨ht,?_⟩ hs
      intro z hz
      obtain ⟨lo,hi⟩ := Tree.interval (t := .node s l r) ht hz
      exact best_span c lo hi h
    · obtain ⟨hr,er⟩ := jh ht.2.2 hs
      obtain ⟨hl,el⟩ := ih ht.2.1 hr
      exact ⟨hl, by rw [el,er,Tree.rays,List.append_assoc]⟩

theorem pieces_ok {t : Tree} (ht : t.Valid) (b : Beam) :
    (∀ p ∈ pieces t b, safePiece (lines b) p) ∧ merge (pieces t b) = t.rays := by
  have a := form_ok (lines b) (ps := []) ht (by simp)
  exact ⟨a.1,a.2.trans (by simp [merge])⟩

theorem isum_fold {α : Type} (xs : List α) (f : α → Int) (x : Int) :
    xs.foldl (fun a t => a+f t) x = x + isum xs f := by
  induction xs generalizing x with
  | nil => simp [isum]
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp [isum,add_assoc]

theorem sum_pieces (c : Lines) (ps : List Piece) (f : Piece → Int) (g : Ray → Int)
    (hs : ∀ p ∈ ps, safePiece c p)
    (hp : ∀ p, safePiece c p → f p = isum p.tree.rays g) :
    isum ps f = isum (merge ps) g := by
  induction ps with
  | nil => simp [isum,merge]
  | cons a ps ih =>
    rw [show merge (a::ps) = a.tree.rays ++ merge ps by simp [merge],isum_append,
      ← ih (fun s h => hs s (List.mem_cons_of_mem _ h)),← hp a (hs a (by simp))]
    simp [isum]

theorem baseCost_eq {t : Tree} (ht : t.Valid) (b : Beam) :
    baseCost (pieces t b) = isum t.rays (fun r => height (lines b) (X r)) := by
  obtain ⟨hs,e⟩ := pieces_ok ht b
  rw [baseCost,isum_fold,zero_add,← e]
  apply sum_pieces _ _ _ _ hs
  intro p hp
  have h := Tree.apply_eq hp.1 ⟨p.line.a,p.line.b,0⟩
  simp only [Stats.apply,zero_mul,add_zero,Poly.eval,zero_add] at h
  refine h.trans (isum_congr _ ?_)
  intro r hr
  rw [← hp.2 r hr,Mono.eval,add_comm]

theorem extra_eq {t : Tree} (ht : t.Valid) (b : Beam) (p : Poly) (k : Int) :
    extra (pieces t b) p k =
      isum t.rays (fun r => max 0 (p.eval (X r) - k*height (lines b) (X r))) := by
  obtain ⟨hs,e⟩ := pieces_ok ht b
  rw [extra,isum_fold,zero_add,← e]
  apply sum_pieces _ _ _ _ hs
  intro a ha
  rw [positive_eq _ ha.1]
  apply isum_congr
  intro r hr
  rw [← ha.2 r hr]
  apply congrArg (max 0)
  simp only [Mono.eval,Poly.eval]
  ring

end N18.Harmonic.Tiny
