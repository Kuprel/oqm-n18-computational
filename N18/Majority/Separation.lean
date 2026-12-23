import N18.Majority.Meridian

/-! # Distances to the endpoints of a latitude interval -/
noncomputable section
namespace N18.Majority
open Harmonic (Mix M U coord prob u_pos m_pos coord_mono)

theorem interval_sq {a b x y : ℝ} (h : a ≤ x ∧ x ≤ b) (k : a ≤ y ∧ y ≤ b) :
    (x-y)^2 ≤ (b-a)^2 := by
  have e : |x-y| ≤ b-a := abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2

theorem unit_sq {x y : ℝ} (h : x^2 ≤ y^2) (k : 0 ≤ y) : |x| ≤ y := by
  have e : |x|^2 ≤ y^2 := by rw [sq_abs];exact h
  nlinarith only [k,e]

variable {p q r : Band} {z y y' : ℝ} {u : Mix} {b : Budget}

theorem Band.next_le (h : p.next q = true) : p.z ≤ q.z := by
  simp only [Band.next,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.le

theorem spread_sq (h : p.next q = true) (k : close b p q = true) (hp : Enclosure p) :
    (q.Z-p.Z)^2+(max p.Y q.Y-min p.y q.y)^2 ≤ (prob b.spread)^2 := by
  have hz : p.z ≤ q.z := Band.next_le h
  have hy : min p.lo q.lo ≤ max p.hi q.hi :=
    ((min_le_left _ _).trans hp.ok.order).trans (le_max_left ..)
  unfold close at k
  dsimp only at k
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true k)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub hz,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_sub hy] at hc
  push_cast at hc
  have hx (i j : ℕ) : max (coord i) (coord j) = max (i:ℝ) (j:ℝ)/U := by
    unfold coord
    rcases le_total i j with e|e
    · rw [max_eq_right (Nat.cast_le.mpr e),max_eq_right (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr e) u_pos.le)]
    · rw [max_eq_left (Nat.cast_le.mpr e),max_eq_left (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr e) u_pos.le)]
  have hn (i j : ℕ) : min (coord i) (coord j) = min (i:ℝ) (j:ℝ)/U := by
    unfold coord
    rcases le_total i j with e|e
    · rw [min_eq_left (Nat.cast_le.mpr e),min_eq_left (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr e) u_pos.le)]
    · rw [min_eq_right (Nat.cast_le.mpr e),min_eq_right (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr e) u_pos.le)]
  unfold Band.Y Band.y Band.Z prob
  rw [hx,hn]
  have hu := u_pos
  have hm := m_pos
  field_simp
  linarith only [hc]

theorem spread_bound (hp : Enclosure p) (h : p.next q = true) (k : close b p q = true)
    (hz : u.avg p.Z q.Z = z) (v : LiftRadius p q u y)
    (e : r = p ∨ r = q) (hr : r.y ≤ y' ∧ y' ≤ r.Y) :
    (r.Z-z)^2+(y'-y)^2 ≤ (prob b.spread)^2 := by
  have lt : p.Z ≤ q.Z :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Band.next_le h)) (by positivity)
  have rz : p.Z ≤ r.Z ∧ r.Z ≤ q.Z := by
    rcases e with rfl|rfl
    · exact ⟨le_rfl,lt⟩
    · exact ⟨lt,le_rfl⟩
  have ry : min p.y q.y ≤ y' ∧ y' ≤ max p.Y q.Y := by
    rcases e with rfl|rfl
    · exact ⟨(min_le_left ..).trans hr.1,hr.2.trans (le_max_left ..)⟩
    · exact ⟨(min_le_right ..).trans hr.1,hr.2.trans (le_max_right ..)⟩
  refine le_trans (add_le_add (interval_sq rz ?_) (interval_sq ry ?_)) (spread_sq h k hp)
  · rw [← hz]; exact ⟨u.lower le_rfl lt,u.upper lt le_rfl⟩
  · rw [← v.eq]
    exact ⟨u.lower ((min_le_left ..).trans v.left.1) ((min_le_right ..).trans v.right.1),
      u.upper (v.left.2.trans (le_max_left ..)) (v.right.2.trans (le_max_right ..))⟩

#print axioms spread_bound
end N18.Majority
