import N18.Majority.Line

/-! # Exact moments for a uniform height on any half-open interval -/
noncomputable section
namespace N18.Majority

variable {a b : ℝ}

theorem square_shift (h : 0 ≤ a) (k : a ≤ 1) (x : ℝ) :
    Int.fract (x + -a)^2 =
      Int.fract x ^ 2 - 2*a*Int.fract x + a^2 +
        2*(Int.fract x*below a (Int.fract x)) + (1-2*a)*below a (Int.fract x) := by
  rw [← sub_eq_add_neg,fract_diff x h k]
  unfold below
  split <;> ring

theorem below_first (h : 0 ≤ a) (k : a ≤ 1) :
    height (fun x => x*below a x) = a^2/2 := by
  have hb : Limited (fun x : ℝ => Int.fract x ^ 2) := by
    simpa only [sq] using fract_bounded.mul fract_bounded
  have e := phase_shift hb (-a)
  simp only [square_shift h k] at e
  rw [longitude.add,longitude.add,longitude.add,longitude.sub,longitude.mul,longitude.fixed,
    longitude.mul,longitude.mul] at e
  have ha := height_below h k
  have ht := height_one
  rw [height_eq] at ht ha ⊢
  linarith only [e,ht,ha,congrArg (a * ·) ht,congrArg (a * ·) ha]

def cell (a b x : ℝ) := below b x - below a x

theorem cell_eq (h : a ≤ b) (x : ℝ) :
    cell a b x = if a ≤ x ∧ x < b then 1 else 0 := by
  unfold cell below
  by_cases hb : x < b
  · by_cases ha : x < a
    · simp [hb,ha,not_le.mpr ha]
    · simp [hb,ha,le_of_not_gt ha]
  · simp [hb,not_lt.mpr (h.trans (not_lt.mp hb))]

theorem cell_unit (h : a ≤ b) (x : ℝ) : 0 ≤ cell a b x ∧ cell a b x ≤ 1 := by
  rw [cell_eq h]
  split <;> norm_num

theorem cell_mass (h : 0 ≤ a) (e : a ≤ b) (k : b ≤ 1) :
    height (cell a b) = b-a := by
  change height (fun x => below b x - below a x) = _
  rw [height.sub,height_below h (e.trans k),height_below (h.trans e) k]

theorem cell_first (h : 0 ≤ a) (e : a ≤ b) (k : b ≤ 1) :
    height (fun x => x * cell a b x) = (b^2-a^2)/2 := by
  simp only [cell,mul_sub]
  rw [height.sub,below_first h (e.trans k),below_first (h.trans e) k]
  ring

def rising (a b x : ℝ) := (x-a)*cell a b x/(b-a)
def falling (a b x : ℝ) := (b-x)*cell a b x/(b-a)

theorem rising_mass (h : 0 ≤ a) (e : a ≤ b) (k : b ≤ 1) :
    height (rising a b) = (b-a)/2 := by
  rcases e.eq_or_lt with rfl|ht
  · change height (fun x => (x-a)*cell a a x/(a-a)) = _
    simp
  change height (fun x => (x-a)*cell a b x/(b-a)) = _
  simp only [sub_mul]
  rw [height.div,height.sub,height.mul,cell_first h e k,cell_mass h e k]
  field_simp
  ring

theorem falling_mass (h : 0 ≤ a) (e : a ≤ b) (k : b ≤ 1) :
    height (falling a b) = (b-a)/2 := by
  rcases e.eq_or_lt with rfl|ht
  · change height (fun x => (a-x)*cell a a x/(a-a)) = _
    simp
  change height (fun x => (b-x)*cell a b x/(b-a)) = _
  simp only [sub_mul]
  rw [height.div,height.sub,height.mul,cell_first h e k,cell_mass h e k]
  field_simp
  ring

theorem ramp_bounds (e : a ≤ b) (x : ℝ) :
    0 ≤ falling a b x ∧ 0 ≤ rising a b x ∧ falling a b x+rising a b x = cell a b x := by
  rw [falling,rising,cell_eq e]
  split
  next h =>
    have q := sub_pos.mpr (h.1.trans_lt h.2)
    simp only [mul_one]
    exact ⟨div_nonneg (sub_nonneg.mpr h.2.le) q.le,div_nonneg (sub_nonneg.mpr h.1) q.le,
      by rw [← add_div];field_simp;ring⟩
  next => simp

#print axioms rising_mass
end N18.Majority
