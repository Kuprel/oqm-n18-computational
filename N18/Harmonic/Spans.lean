import N18.Harmonic.Bias

/-!
# Rays through the tilt polygon
-/
noncomputable section
namespace N18.Harmonic

def Dir.T (d : Dir) : ℝ := (d.x:ℝ)/U
def Dir.B (d : Dir) : ℝ := (d.y:ℝ)/U

theorem clear_disk {x y r s : ℤ} (h : secant x y r s = true) :
    ((r:ℝ)/U-(x:ℝ)/U)^2 + ((s:ℝ)/U-(y:ℝ)/U)^2 ≤
    ((r:ℝ)/U*((y:ℝ)/U)-(x:ℝ)/U*((s:ℝ)/U))^2 := by
  have t := Int.cast_le (R:=ℝ) |>.mpr (of_decide_eq_true h)
  push_cast at t
  have hu := u_pos
  field_simp
  linarith only [t]

theorem line_outside {x y r s : ℝ}
    (h : (r-x)^2 + (s-y)^2 ≤ (r*y-x*s)^2)
    (hl : x < r ∨ s < y) (u : Mix) :
    1 ≤ (u.avg x r)^2 + (u.avg y s)^2 := by
  have hn : 0 < (r-x)^2 + (s-y)^2 := by
    rcases hl with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne))
  have he : (r-x)*u.avg y s - (s-y)*u.avg x r = r*y-x*s := by
    unfold Mix.avg
    linear_combination (r*y-x*s)*u.unit
  apply le_of_mul_le_mul_left _ hn
  rw [mul_one]
  refine h.trans ?_
  rw [← he]
  linarith only [sq_nonneg ((r-x)*u.avg x r+(s-y)*u.avg y s)]

theorem Dir.outside {p q : Dir} (h : p.next q = true) (u : Mix) :
    1 ≤ (u.avg p.T q.T)^2 + (u.avg p.B q.B)^2 ∧
    (0 < u.avg p.T q.T ∨ 0 < u.avg p.B q.B) := by
  simp only [Dir.next,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,_,a,b,c,d⟩,e⟩ := h
  constructor
  · refine line_outside (clear_disk e) ?_ u
    exact a.imp (fun t => div_lt_div_of_pos_right (Int.cast_lt.mpr t) u_pos)
      (fun t => div_lt_div_of_pos_right (Int.cast_lt.mpr t) u_pos)
  · have pos (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
        0 < u.avg ((x:ℝ)/U) ((y:ℝ)/U) :=
      lt_of_lt_of_le (lt_min (div_pos (Int.cast_pos.mpr hx) u_pos) (div_pos (Int.cast_pos.mpr hy) u_pos)) (u.lower (min_le_left ..) (min_le_right ..))
    exact d.imp (fun t => pos _ _ t b) (fun t => pos _ _ c t)

def Edge (xs : List Dir) (p q : Dir) := ∃ a b, xs = a ++ p :: q :: b

theorem Edge.mem {xs : List Dir} {p q : Dir} (h : Edge xs p q) : p ∈ xs ∧ q ∈ xs := by
  obtain ⟨a,b,rfl⟩ := h
  simp

theorem Edge.test {f : Dir → Dir → Bool} {xs : List Dir} {p q : Dir}
    (h : Edge xs p q) (hs : walk f xs = true) : f p q = true := by
  obtain ⟨a,b,rfl⟩ := h
  have aux (a : List Dir) (r : Dir) (h : steps f r (a ++ p :: q :: b) = true) :
      f p q = true := by
    induction a generalizing r with
    | nil => simp only [List.nil_append,steps,Bool.and_eq_true] at h; exact h.2.1
    | cons x xs ih =>
      simp only [List.cons_append,steps,Bool.and_eq_true] at h
      exact ih x h.2
  cases a with
  | nil =>
    simp only [List.nil_append,walk,steps,Bool.and_eq_true] at hs
    exact hs.2.1
  | cons x xs =>
    simp only [List.cons_append,walk,Bool.and_eq_true] at hs
    exact aux _ _ hs.2

theorem find_edge {xs : List Dir} (hs : walk Dir.next xs = true) (f : Dir → ℝ)
    (first : ∀ d : Dir, d.x ≤ 0 → 0 < d.y → f d ≤ 0)
    (last : ∀ d : Dir, d.y ≤ 0 → 0 < d.x → 0 ≤ f d) :
    ∃ p q, Edge xs p q ∧ f p ≤ 0 ∧ 0 ≤ f q := by
  have aux (a b : Dir) (l : List Dir) (h : steps Dir.next b l = true)
      (ha : f a ≤ 0) : ∃ p q, Edge (a::b::l) p q ∧ f p ≤ 0 ∧ 0 ≤ f q := by
    induction l generalizing a b with
    | nil =>
      simp only [steps,decide_eq_true_eq] at h
      exact ⟨a,b,⟨[],[],rfl⟩,ha,last _ h.1 h.2⟩
    | cons d ds ih =>
      rcases le_total 0 (f b) with hb|hb
      · exact ⟨a,b,⟨[],d::ds,rfl⟩,ha,hb⟩
      simp only [steps,Bool.and_eq_true] at h
      obtain ⟨p,q,⟨u,v,e⟩,hp,hq⟩ := ih _ _ h.2 hb
      exact ⟨p,q,⟨a::u,v,congrArg (a :: ·) e⟩,hp,hq⟩
  match xs with
  | [] => simp [walk] at hs
  | [a] =>
    simp only [walk,steps,Bool.and_eq_true,decide_eq_true_eq] at hs
    exact False.elim (not_lt.mpr hs.1.1 hs.2.2)
  | a::b::l =>
    simp only [walk,steps,Bool.and_eq_true,decide_eq_true_eq] at hs
    exact aux a b l hs.2.2 (first _ hs.1.1 hs.1.2)

structure Through (xs : List Dir) (t h : ℝ) where
  p : Dir
  q : Dir
  pair : Edge xs p q
  u : Mix
  r : ℝ
  ge : 1 ≤ r
  t_eq : u.avg p.T q.T = r*t
  h_eq : u.avg p.B q.B = r*h

theorem tilt_spans {xs : List Dir} (hs : walk Dir.next xs = true)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t^2+h^2=1) :
    Nonempty (Through xs t h) := by
  let f (p : Dir) := p.T*h - p.B*t
  have first (p : Dir) (hx : p.x ≤ 0) (hy : 0 < p.y) : f p ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hx) u_pos.le) hh).trans
      (mul_nonneg (div_nonneg (Int.cast_pos.mpr hy |>.le) u_pos.le) ht))
  have last (p : Dir) (hy : p.y ≤ 0) (hx : 0 < p.x) : 0 ≤ f p :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hy) u_pos.le) ht).trans
      (mul_nonneg (div_nonneg (Int.cast_pos.mpr hx |>.le) u_pos.le) hh))
  obtain ⟨p,q,hpq,hp,hq⟩ := find_edge hs f first last
  obtain ⟨u,hu⟩ := Mix.get hp hq
  unfold f at hu
  rw [u.sub,u.mul,u.mul] at hu
  obtain ⟨ho,hpos⟩ := Dir.outside (hpq.test hs) u
  let r := (u.avg p.T q.T)*t + (u.avg p.B q.B)*h
  have hx : u.avg p.T q.T = r*t := by
    unfold r
    linear_combination h*hu - (u.avg p.T q.T)*he
  have hy : u.avg p.B q.B = r*h := by
    unfold r
    linear_combination -t*hu - (u.avg p.B q.B)*he
  rw [hx,hy, mul_pow,mul_pow,← mul_add,he,mul_one] at ho
  have hr : 0 ≤ r := by
    by_contra! hn
    rw [hx,hy] at hpos
    exact hpos.elim (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le ht))
      (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le hh))
  exact ⟨⟨p,q,hpq,u,r,by nlinarith only [hr,ho],hx,hy⟩⟩

#print axioms tilt_spans

end N18.Harmonic
