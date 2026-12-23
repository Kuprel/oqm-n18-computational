import N18.Harmonic.Large
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Continuous latitude basis and its restriction to the grid
-/
noncomputable section
namespace N18.Harmonic
abbrev Segment := Fin 13

def atKnot (k : K) : ℝ := (knot k : ℝ) / U
def Lat.Z (p : Lat) : ℝ := (p.z:ℝ) / U
def Lat.top (p : Lat) : ℝ := (p.hi:ℝ) / U
def Lat.bottom (p : Lat) : ℝ := (p.lo:ℝ) / U

theorem knot_mono : StrictMono knot := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide

theorem ak_mono : StrictMono atKnot :=
  fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr (knot_mono h)) u_pos

@[simp] theorem first_knot : atKnot 0 = 0 := by
  unfold atKnot
  rw [show knot 0 = 0 by decide,Nat.cast_zero,zero_div]

@[simp] theorem last_knot : atKnot (Fin.last 13) = 1 := by
  unfold atKnot
  rw [show knot (Fin.last 13) = U by decide,div_self u_pos.ne']

def ramp (j : Segment) (x : ℝ) :=
  max 0 (min 1 ((x-atKnot j.castSucc)/(atKnot j.succ-atKnot j.castSucc)))

def before (k : K) (x : ℝ) :=
  if h : 0 < k.val then ramp ⟨k.val-1,by omega⟩ x else 1

def afterK (k : K) (x : ℝ) :=
  if h : k.val < 13 then ramp ⟨k.val,h⟩ x else 0

def tent (x : ℝ) (k : K) := before k x - afterK k x

theorem tent_continuous (k : K) : Continuous (fun x => tent x k) := by
  unfold tent before afterK
  simp only [ramp]
  split <;> split <;> fun_prop

variable {x : ℝ} {j : Segment} {k : K}

theorem rise (j : Segment) : atKnot j.castSucc < atKnot j.succ :=
  ak_mono (Fin.castSucc_lt_succ)

theorem ramp_zero (h : x ≤ atKnot j.castSucc) : ramp j x = 0 := by
  exact max_eq_left (min_le_of_right_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (rise _).le)))

theorem ramp_one (h : atKnot j.succ ≤ x) : ramp j x = 1 := by
  unfold ramp
  rw [min_eq_left ((one_le_div (sub_pos.mpr (rise j))).mpr (by linarith)),max_eq_right zero_le_one]

theorem tent_left (h : x ≤ atKnot k) : afterK k x = 0 := by
  unfold afterK
  split
  · exact ramp_zero h
  · rfl

theorem tent_right (h : atKnot k ≤ x) : before k x = 1 := by
  unfold before
  split
  · apply ramp_one
    exact le_trans (ak_mono.monotone (by change k.val-1+1 ≤ k.val; omega)) h
  · rfl

def leftPart (j : Segment) (x : ℝ) :=
  (atKnot j.succ - x) / (atKnot j.succ - atKnot j.castSucc)
def rightPart (j : Segment) (x : ℝ) :=
  (x - atKnot j.castSucc) / (atKnot j.succ - atKnot j.castSucc)

theorem parts_sum (j : Segment) (x : ℝ) : leftPart j x + rightPart j x = 1 := by
  unfold leftPart rightPart
  rw [← add_div,sub_add_sub_cancel,div_self (sub_pos.mpr (rise _)).ne']

theorem tent_eq (hl : atKnot j.castSucc ≤ x) (hr : x ≤ atKnot j.succ) (k : K) :
    tent x k = (if k = j.castSucc then leftPart j x else 0) +
      (if k = j.succ then rightPart j x else 0) := by
  have hd := sub_pos.mpr (rise j)
  have he : ramp j x = rightPart j x := by
    unfold ramp rightPart
    rw [min_eq_right ((div_le_one hd).mpr (by linarith)),
      max_eq_right (div_nonneg (sub_nonneg.mpr hl) hd.le)]
  have hj : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ).ne
  unfold tent
  by_cases e : k = j.castSucc
  · subst k
    rw [if_pos rfl,if_neg hj,tent_right hl]
    rw [show afterK j.castSucc x = ramp j x by simp [afterK]]
    rw [he]
    linarith [parts_sum j x]
  by_cases f : k = j.succ
  · subst k
    rw [if_neg e,if_pos rfl,tent_left hr,sub_zero,zero_add]
    simpa [before] using he
  rw [if_neg e,if_neg f]
  rcases lt_or_gt_of_ne e with h|h
  · rw [tent_right ((ak_mono h).le.trans hl)]
    unfold afterK
    change k.val < j.val at h
    rw [dif_pos (show k.val < 13 by omega)]
    rw [ramp_one ((ak_mono.monotone (by change k.val+1 ≤ j.val;omega)).trans hl)]
    norm_num
  · have ha : j.succ < k := by
      change j.val < k.val at h
      have hd : k.val ≠ j.val+1 := fun e => f (Fin.ext e)
      change j.val+1 < k.val
      omega
    rw [tent_left (hr.trans (ak_mono ha).le)]
    unfold before
    change j.val+1 < k.val at ha
    rw [dif_pos (show 0 < k.val by omega)]
    rw [ramp_zero (hr.trans (ak_mono.monotone (by change j.val+1 ≤ k.val-1; omega)))]
    norm_num

theorem knot_covered {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ j : Segment, atKnot j.castSucc ≤ x ∧ x ≤ atKnot j.succ := by
  have step (i : K) (h : x ≤ atKnot i) :
      ∃ j : Segment, atKnot j.castSucc ≤ x ∧ x ≤ atKnot j.succ := by
    induction i using Fin.induction with
    | zero => exact ⟨0,first_knot.le.trans hx, h.trans (ak_mono.monotone (Fin.zero_le _))⟩
    | succ i ih =>
      rcases le_total (atKnot i.castSucc) x with hl|hl
      · exact ⟨i,hl,h⟩
      · exact ih hl
  exact step (Fin.last 13) (by rwa [last_knot])

theorem tent_formula (hl : atKnot j.castSucc ≤ x) (hr : x ≤ atKnot j.succ)
    (v : K → ℝ) :
    ∑ k, v k * tent x k = v j.castSucc*leftPart j x + v j.succ*rightPart j x := by
  simp [tent_eq hl hr,mul_add,mul_ite,Finset.sum_add_distrib]

theorem tent_unit (h : 0 ≤ x) (h' : x ≤ 1) :
    (∀ k, 0 ≤ tent x k) ∧ ∑ k, tent x k = 1 := by
  obtain ⟨j,hl,hr⟩ := knot_covered h h'
  have hd := sub_pos.mpr (rise j)
  constructor
  · intro k
    rw [tent_eq hl hr]
    exact add_nonneg
      (by split; exact div_nonneg (sub_nonneg.mpr hr) hd.le;exact le_rfl)
      (by split; exact div_nonneg (sub_nonneg.mpr hl) hd.le;exact le_rfl)
  · simpa only [one_mul,parts_sum] using tent_formula hl hr (fun _ => 1)

theorem tent_linear {a b u v : ℝ} (ha : atKnot j.castSucc ≤ a) (hb : b ≤ atKnot j.succ)
    (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) (k : K) :
    tent (u*a+v*b) k = u * tent a k + v * tent b k := by
  have h : a ≤ u*a+v*b := by
    linarith only [mul_le_mul_of_nonneg_left hab hv,congrArg (· * a) he]
  have h' : u*a+v*b ≤ b := by
    linarith only [mul_le_mul_of_nonneg_left hab hu,congrArg (· * b) he]
  rw [tent_eq (ha.trans h) (h'.trans hb),tent_eq ha (hab.trans hb),tent_eq (ha.trans hab) hb]
  have hl : leftPart j (u*a+v*b) = u*leftPart j a + v*leftPart j b := by
    unfold leftPart
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    congr 1
    linarith only [congrArg (· * atKnot j.succ) he]
  have hr : rightPart j (u*a+v*b) = u*rightPart j a + v*rightPart j b := by
    linarith only [parts_sum j (u*a+v*b),hl,he,
      congrArg (u*·) (parts_sum j a),congrArg (v*·) (parts_sum j b)]
  rw [hl,hr]
  split_ifs <;> ring

theorem Lat.on_segment {z : Lat} (hl : knot z.j.castSucc ≤ z.z) (hr : z.z ≤ knot z.j.succ) :
    z.Normal ∧ tent z.Z = z.hat := by
  have h : atKnot z.j.castSucc ≤ z.Z :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) u_pos.le
  have h' : z.Z ≤ atKnot z.j.succ :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) u_pos.le
  have e : leftPart z.j z.Z = z.l := by
    unfold leftPart atKnot Z l left span
    rw [Nat.cast_sub hr,Nat.cast_sub (hl.trans hr),← sub_div,← sub_div,
      div_div_div_cancel_right₀ u_pos.ne']
  have e' : rightPart z.j z.Z = z.r := by
    unfold rightPart atKnot Z r right span
    rw [Nat.cast_sub hl,Nat.cast_sub (hl.trans hr),← sub_div,← sub_div,
      div_div_div_cancel_right₀ u_pos.ne']
  refine ⟨by rw [Normal,← e,← e',parts_sum],?_⟩
  funext k
  rw [tent_eq h h',e,e']
  rfl

#print axioms Lat.on_segment

end N18.Harmonic
