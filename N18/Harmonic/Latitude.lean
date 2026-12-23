import N18.Harmonic.Point
import N18.LatitudeMesh

/-!
# Integrating a majorant specified at the latitude nodes

The values at the nodes may depend on all the stored coordinates.
The change along one segment is the difference of two cap functions.
-/
noncomputable section
namespace N18.Harmonic
open N18.Quadrature MeasureTheory

def Lat.pt (p : Lat) : Pt := ⟨p.Z,p.top⟩

theorem Lat.nn (p : Lat) : 0 ≤ p.Z := by unfold Z; positivity

theorem Lat.low (p : Lat) : 0 ≤ p.bottom := by unfold bottom; positivity

theorem Lat.high (p : Lat) : 0 ≤ p.top := by unfold top; positivity

theorem Lat.ok {p : Lat} (hp : p.check = true) :
    p.bottom ≤ p.top ∧ p.Z ≤ 1 ∧ p.Z^2+p.bottom^2 ≤ 1 ∧ 1 ≤ p.Z^2+p.top^2 := by
  simp only [Lat.check,decide_eq_true_eq] at hp
  obtain ⟨_,_,hz,hl,_,hb,ht⟩ := hp
  unfold Z bottom top
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) u_pos.le,
    (div_le_one u_pos).mpr (Nat.cast_le.mpr hz),?_,?_⟩
  · rw [div_pow,div_pow,← add_div,div_le_one (pow_pos u_pos _)]
    exact_mod_cast hb
  · rw [div_pow,div_pow,← add_div,one_le_div (pow_pos u_pos _)]
    exact_mod_cast ht

theorem Lat.link {p q : Lat} (h : p.next q = true) : p.pt.Link q.pt := by
  simp only [Lat.next,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨coord_mono h.1.1,p.high,q.high,?_⟩
  have hh := clear_disk h.2
  simp only [Int.cast_natCast] at hh
  exact hh

theorem Lat.part {p q : Lat} (h : p.next q = true) (hp : p.check = true)
    (hq : q.check = true) {z y : ℝ} (he : z^2+y^2=1) (hy : 0 ≤ y)
    (hl : p.Z ≤ z) (hr : z ≤ q.Z) :
    ∃ (u : Mix) (a b : ℝ), p.bottom ≤ a ∧ a ≤ p.top ∧ q.bottom ≤ b ∧ b ≤ q.top ∧
      u.avg p.Z q.Z=z ∧ u.avg a b=y := by
  obtain ⟨s,t,hs,ht,hu,hz,hv⟩ := (Lat.link h).spans he.le hl hr
  let u : Mix := ⟨s,t,hs,ht,hu⟩
  have h1 := Lat.ok hp
  have h2 := Lat.ok hq
  have hd := u.disk h1.2.2.1 h2.2.2.1
  change u.avg p.Z q.Z = z at hz
  rw [hz] at hd
  have hlow : u.avg p.bottom q.bottom ≤ y := by nlinarith only [hd,hy,he]
  obtain ⟨a,b,ha,ha',hb,hb',e⟩ := u.fill h1.1 h2.1 hlow hv
  exact ⟨u,a,b,ha,ha',hb,hb',hz,e⟩

namespace Trapezoid
open Radial

def increments (F : Lat → ℝ) (p : Lat) : List Lat → ℝ → ℝ
  | [],_ => 0
  | q::qs,z => Quadrature.part p.pt q.pt z * (F q-F p) + increments F q qs z

theorem end_step {prev : ℕ} {p : Lat} (h : staircase prev p [] = true) :
    p.Z = 1 ∧ 2*p.weight = 1-coord prev := by
  simp only [staircase,decide_eq_true_eq] at h
  have e : (p.w:ℝ)+prev = U := by exact_mod_cast h.2
  unfold Lat.Z Lat.weight coord
  rw [h.1,div_self u_pos.ne']
  refine ⟨rfl,?_⟩
  have := u_pos
  field_simp
  linarith

theorem cons_step {prev : ℕ} {p q : Lat} {qs : List Lat}
    (h : staircase prev p (q::qs) = true) :
    p.next q = true ∧ 2*p.weight = q.Z-coord prev ∧ staircase p.z q qs = true := by
  simp only [staircase,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : (p.w:ℝ)+prev = q.z := by exact_mod_cast h.1.2
  refine ⟨h.1.1,?_,h.2⟩
  unfold Lat.Z Lat.weight coord
  have := u_pos
  field_simp
  linarith

theorem inc_zero (F : Lat → ℝ) {prev : ℕ} {p : Lat} {ps : List Lat}
    (h : staircase prev p ps = true) {z : ℝ} (hz : z ≤ p.Z) :
    increments F p ps z = 0 := by
  induction ps generalizing p prev with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨h₁,_,h₂⟩ := cons_step h
    have hq := hz.trans (Lat.link h₁).1.le
    change z ≤ p.pt.z at hz
    rw [increments,ih h₂ hq,Quadrature.part,max_eq_right (sub_nonpos.mpr hz),
      max_eq_right (sub_nonpos.mpr hq)]
    simp

theorem inc_mean (F : Lat → ℝ) {prev : ℕ} {p : Lat} {ps : List Lat}
    (h : staircase prev p ps = true) (good : ∀ q ∈ p::ps, q.check = true) :
    Integrable (fun x => lengthMass x * increments F p ps |height x|) ∧
    (∫ x, lengthMass x * increments F p ps |height x|) =
      (2*Harmonic.total (p::ps) (fun z => F z * z.weight) -
        (2-coord prev-p.Z)*F p) * Radial.total pole := by
  induction ps generalizing prev p with
  | nil =>
    obtain ⟨hz,hw⟩ := end_step h
    simp only [increments,mul_zero]
    refine ⟨integrable_zero _ _ _,?_⟩
    rw [integral_zero,total_cons,hz]
    simp only [Harmonic.total,List.map_nil,List.sum_nil,add_zero]
    rw [show 2 * (F p * p.weight) = 2*p.weight * F p by ring,hw]
    ring
  | cons q qs ih =>
    obtain ⟨h₁,hw,h₂⟩ := cons_step h
    have good' : ∀ r ∈ q::qs, r.check = true :=
      fun _ e => good _ (List.mem_cons_of_mem _ e)
    obtain ⟨hi,he⟩ := part_mean p.nn (Lat.ok (good' q (by simp))).2.1 (Lat.link h₁)
    obtain ⟨hi',he'⟩ := ih h₂ good'
    simp only [increments,mul_add,← mul_assoc]
    refine ⟨(hi.mul_const _).add hi',?_⟩
    erw [integral_add (hi.mul_const _) hi',integral_mul_const,he,he',total_cons p]
    change (2-p.Z-q.Z)*Radial.total pole * (F q - F p) +
      (2*Harmonic.total (q::qs) (fun z => F z * z.weight) - (2-p.Z-q.Z)*F q) *
        Radial.total pole = _
    linear_combination -F p * Radial.total pole * hw

theorem majorize (F : Lat → ℝ) {prev : ℕ} {p : Lat} {ps : List Lat}
    (h : staircase prev p ps = true) (good : ∀ q ∈ p::ps, q.check = true)
    (z D : ℝ) (hl : p.Z ≤ z) (hu : z ≤ 1)
    (exactAt : ∀ q ∈ p::ps, z=q.Z → D ≤ F q)
    (mix : ∀ a ∈ p::ps, ∀ b ∈ p::ps, a.next b = true → a.Z ≤ z → z ≤ b.Z →
      ∀ u : Mix, u.avg a.Z b.Z = z → D ≤ u.avg (F a) (F b)) :
    D ≤ F p + increments F p ps z := by
  induction ps generalizing prev p with
  | nil =>
    have e := (end_step h).1
    rw [increments,add_zero]
    exact exactAt p (by simp) (le_antisymm (hu.trans_eq e.symm) hl)
  | cons q qs ih =>
    obtain ⟨h₁,_,h₂⟩ := cons_step h
    have hd : p.Z < q.Z := (Lat.link h₁).1
    have mem {r : Lat} (e : r ∈ q::qs) : r ∈ p::q::qs := List.mem_cons_of_mem _ e
    rw [increments,Quadrature.part]
    simp only [Lat.pt,max_eq_left (sub_nonneg.mpr hl)]
    rcases le_total z q.Z with hr|hr
    · rw [max_eq_right (sub_nonpos.mpr hr),sub_zero,inc_zero F h₂ hr,add_zero]
      obtain ⟨u,e⟩ := Mix.get hl hr
      have hh := mix p (by simp) q (by simp) h₁ hl hr u e
      have he : (z-p.Z)/(q.Z-p.Z)=u.b := by
        rw [div_eq_iff (sub_pos.mpr hd).ne']
        unfold Mix.avg at e
        linarith only [e,congrArg (· * p.Z) u.unit]
      rw [he]
      unfold Mix.avg at hh
      linarith only [hh,congrArg (· * F p) u.unit]
    · rw [max_eq_left (sub_nonneg.mpr hr),sub_sub_sub_cancel_left,
        div_self (sub_pos.mpr hd).ne',one_mul]
      have hb := ih h₂ (fun _ e => good _ (mem e)) hr
        (fun _ e => exactAt _ (mem e)) (fun _ e _ f => mix _ (mem e) _ (mem f))
      linarith only [hb]

#print axioms inc_mean

theorem mean_bound {xs : List Lat} (hv : latitudes xs = true)
    (F : Lat → ℝ) (f : E → ℝ) (hf : Integrable f)
    (bound : ∀ x : E, ∃ D : ℝ, f x ≤ lengthMass x * D ∧
      (∀ q ∈ xs, |height x| = q.Z → D ≤ F q) ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a.next b = true → a.Z ≤ |height x| → |height x| ≤ b.Z →
        ∀ u : Mix, u.avg a.Z b.Z = |height x| → D ≤ u.avg (F a) (F b))) :
    ∫ x, f x ≤ 2*Radial.total pole * Harmonic.total xs (fun z => F z * z.weight) := by
  cases xs with
  | nil => simp [latitudes] at hv
  | cons p ps =>
    simp only [latitudes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hv
    obtain ⟨good,hp,h⟩ := hv
    have hz : p.Z = 0 := by rw [Lat.Z,hp,Nat.cast_zero,zero_div]
    obtain ⟨hi,he⟩ := inc_mean F h good
    have ha : (∫ x, f x) ≤ ∫ x, lengthMass x * F p +
        lengthMass x * increments F p ps |height x| := by
      apply integral_mono hf ((lengthMass_int.mul_const _).add hi)
      intro x
      obtain ⟨D,h₁,h₂,h₃⟩ := bound x
      rw [Pi.add_apply,← mul_add]
      exact h₁.trans (mul_le_mul_of_nonneg_left (majorize F h good _ _
        (hz.le.trans (abs_nonneg _)) (height_bound x) h₂ h₃) (length_nonneg _))
    rw [integral_add (lengthMass_int.mul_const _) hi,integral_mul_const,meanLength,he,hz,
      show coord 0 = 0 by simp [coord]] at ha
    linarith only [ha]

#print axioms mean_bound

end Trapezoid
end N18.Harmonic
