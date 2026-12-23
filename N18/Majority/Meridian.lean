import N18.Majority.Travel

/-! # Interpolation between consecutive latitude enclosures -/
noncomputable section
namespace N18.Majority
open Harmonic (Mix M U coord prob u_pos m_pos coord_mono)

variable {p q : Band} {z y : ℝ}

structure Enclosure (p : Band) : Prop where
  ok : p.Sane
  inside : p.Z^2+p.y^2 ≤ 1
  outside : 1 ≤ p.Z^2+p.Y^2
  top : p.Z^2+p.Y^2 ≤ (101/100)^2

theorem Band.encloses (h : p.check = true) : Enclosure p := by
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine ⟨⟨a,b,c⟩,?_,?_,?_⟩
  · have k := Nat.cast_le (α:=ℝ) |>.mpr d
    push_cast at k
    unfold Z Band.y coord
    have hp := u_pos
    field_simp
    linarith only [k]
  · have k := Nat.cast_le (α:=ℝ) |>.mpr e
    push_cast at k
    unfold Z Y coord
    have hp := u_pos
    field_simp
    linarith only [k]
  · have k := Nat.cast_le (α:=ℝ) |>.mpr f
    norm_num [Z,Y,coord,limit,U] at k ⊢
    linarith only [k]

theorem Band.nonneg (p : Band) : 0 ≤ p.Z := by unfold Z; positivity
theorem Band.yn (p : Band) : 0 ≤ p.y := by unfold Band.y coord; positivity

theorem Band.Sane.sorted (hp : p.Sane) : p.y ≤ p.Y :=
  coord_mono.monotone hp.order

theorem Band.Sane.unit (hp : p.Sane) : p.Z ≤ 1 := by
  apply (div_le_one (by have := u_pos;positivity : 0 < 3*(U:ℝ))).mpr
  exact_mod_cast hp.height

theorem Band.Sane.radius (hp : p.Sane) : p.Y ≤ 101/100 := by
  apply (div_le_iff₀ u_pos).mpr
  exact (Nat.cast_le (α:=ℝ) |>.mpr hp.bound).trans (by norm_num [limit,U])

theorem Enclosure.bound (hp : Enclosure p) (hy : p.y ≤ y ∧ y ≤ p.Y) :
    p.Z^2+y^2 ≤ (101/100)^2 :=
  (add_le_add_right (pow_le_pow_left₀ (p.yn.trans hy.1) hy.2 2) _).trans hp.top

theorem exterior_sound {x y r s : ℤ} (h : exterior x y r s = true)
    (e : 1 ≤ ((x:ℝ)/(3*U))^2+((y:ℝ)/(3*U))^2)
    (e' : 1 ≤ ((r:ℝ)/(3*U))^2+((s:ℝ)/(3*U))^2)
    (lt : x < r) (u : Mix) :
    1 ≤ (u.avg ((x:ℝ)/(3*U)) ((r:ℝ)/(3*U)))^2 +
      (u.avg ((y:ℝ)/(3*U)) ((s:ℝ)/(3*U)))^2 := by
  have hu := u_pos
  simp only [exterior,decide_eq_true_eq] at h
  rcases h with h|h|h
  · refine Harmonic.line_outside ?_
      (.inl (div_lt_div_of_pos_right (Int.cast_lt.mpr lt) (by positivity))) u
    have k := Int.cast_le (R:=ℝ) |>.mpr h
    push_cast at k
    field_simp
    linarith only [k]
  · have k := Int.cast_le (R:=ℝ) |>.mpr h
    push_cast at k
    apply e.trans
    have dot : 0 ≤ ((x:ℝ)/(3*U))*((r:ℝ)/(3*U)-(x:ℝ)/(3*U))+
        ((y:ℝ)/(3*U))*((s:ℝ)/(3*U)-(y:ℝ)/(3*U)) := by
      field_simp
      linarith only [k]
    have aux (a b : ℝ) : u.avg a b = a + u.b*(b-a) := by
      unfold Mix.avg
      linear_combination a*u.unit
    rw [aux,aux]
    linarith only [mul_nonneg u.right dot,
      sq_nonneg (u.b*((r:ℝ)/(3*U)-(x:ℝ)/(3*U))),
      sq_nonneg (u.b*((s:ℝ)/(3*U)-(y:ℝ)/(3*U)))]

  · have k := Int.cast_le (R:=ℝ) |>.mpr h
    push_cast at k
    apply e'.trans
    have dot : 0 ≤ ((r:ℝ)/(3*U))*((x:ℝ)/(3*U)-(r:ℝ)/(3*U))+
        ((s:ℝ)/(3*U))*((y:ℝ)/(3*U)-(s:ℝ)/(3*U)) := by
      field_simp
      linarith only [k]
    have aux (a b : ℝ) : u.avg a b = b + u.a*(a-b) := by
      unfold Mix.avg
      linear_combination b*u.unit
    rw [aux,aux]
    linarith only [mul_nonneg u.left dot,
      sq_nonneg (u.a*((x:ℝ)/(3*U)-(r:ℝ)/(3*U))),
      sq_nonneg (u.a*((y:ℝ)/(3*U)-(s:ℝ)/(3*U)))]

theorem Band.next_outside (hp : Enclosure p) (hq : Enclosure q) (h : p.next q = true) (u : Mix) :
    1 ≤ (u.avg p.Z q.Z)^2 + (u.avg p.Y q.Y)^2 := by
  simp only [next,Bool.and_eq_true,decide_eq_true_eq] at h
  have k := exterior_sound h.2
  push_cast at k
  have eq (a : ℝ) : 3*a/(3*U) = a/U := by ring
  simp only [eq] at k
  exact k hp.outside hq.outside (by exact_mod_cast h.1) u

structure LiftRadius (p q : Band) (u : Mix) (y : ℝ) where
  l : ℝ
  r : ℝ
  left : p.y ≤ l ∧ l ≤ p.Y
  right : q.y ≤ r ∧ r ≤ q.Y
  eq : u.avg l r = y

theorem radius_exists (hp : Enclosure p) (hq : Enclosure q) (h : p.next q = true)
    (u : Mix) (hz : u.avg p.Z q.Z = z) (hy : 0 ≤ y) (he : z^2+y^2=1) :
    Nonempty (LiftRadius p q u y) := by
  have lo := u.disk hp.inside hq.inside
  have hi := Band.next_outside hp hq h u
  rw [hz] at lo hi
  have hr := u.lower (p.yn.trans hp.ok.sorted) (q.yn.trans hq.ok.sorted)
  obtain ⟨a,b,w,x,v,t,e⟩ := u.fill hp.ok.sorted hq.ok.sorted
    (show u.avg p.y q.y ≤ y by nlinarith only [lo,hy,he])
    (show y ≤ u.avg p.Y q.Y by nlinarith only [hi,hr,he])
  exact ⟨⟨a,b,⟨w,x⟩,⟨v,t⟩,e⟩⟩

#print axioms radius_exists
end N18.Majority
