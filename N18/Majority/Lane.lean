import N18.Majority.Sampling
import N18.Majority.Mesh
import N18.Majority.Separation

/-! # Lifting a list of widths to the windows indexed by its points -/
noncomputable section
namespace N18.Majority
open Harmonic (U u_pos coord)

variable {α : Type} {z : α → ℕ} {y : α → ℝ} {t : α → ℕ → Bool}
  {d : ℝ} {w : Window α} {ps : List α} {l : ℕ}

theorem sweep_window (hy : ∀ p, y p = z p / d) (hd : 0 < d)
    (hw : w ∈ windows y ((l:ℝ)/d) ps) (ho : w.Ok y) (h : sweep z t l ps = true) :
    ∃ n, t w.point n = true ∧ w.area = n/(2*d) := by
  have step (a b : ℕ) (k : (a:ℝ)/d ≤ b/d) :
      ((b:ℝ)/d - a/d)/2 = (↑(b-a:ℕ):ℝ)/(2*d) := by
    have e : a ≤ b := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hd).mp k)
    rw [Nat.cast_sub e]
    ring
  induction ps generalizing l with
  | nil => simp [windows] at hw
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [windows,List.mem_singleton] at hw
      subst w
      refine ⟨_,h,?_⟩
      have k : (l:ℝ) / d ≤ y p := ho.left
      rw [hy] at k
      simpa only [Window.area,hy] using step l (z p) k
    | cons q ps =>
      rw [windows,List.mem_cons] at hw
      rw [sweep,Bool.and_eq_true] at h
      rcases hw with rfl|hw
      · refine ⟨_,h.1,?_⟩
        have k : (l:ℝ) / d ≤ y q := ho.left.trans ho.right
        rw [hy] at k
        simpa only [Window.area,hy] using step l (z q) k
      · rw [hy p] at hw
        exact ih hw h.2

theorem sweep_each {p : α} (h : sweep z t l ps = true) (hp : p ∈ ps) :
    ∃ n, t p n = true := by
  induction ps generalizing l with
  | nil => simp at hp
  | cons q ps ih =>
    cases ps with
    | nil =>
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨_,h⟩
    | cons r ps =>
      rw [sweep,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨_,h.1⟩
      exact ih h.2 hp

def northY (p : North) := p.b.Z
def tripleY (p : Triple) := coord p.x
def windowsN (g : Spec) := windows northY 0 g.ns
def windowsF (g : Spec) := windows tripleY 0 g.ts

structure AreaN (w : Window North) : Prop where
  good : w.point.h.good = true
  area : w.point.h.weight = w.area

structure AreaF (w : Window Triple) : Prop where
  a : w.point.h₁.weight = 2*w.area/3
  b : w.point.h₂.weight = w.area/3
  c : w.point.h₃.weight = w.area/3
  d : w.point.h₄.weight = 2*w.area/3
  e : w.point.h₅.weight = w.area/3

theorem area_north {g : Spec} {w : Window North} (h : weightsOK g = true)
    (hw : w ∈ windowsN g) (ho : w.Ok northY) : AreaN w := by
  simp only [weightsOK,Bool.and_eq_true] at h
  have hd : 0 < 3*(U:ℝ) := by have := u_pos; positivity
  obtain ⟨n,k,e⟩ := sweep_window (y:=northY) (w:=w) (fun p => rfl) hd
    (by simpa only [windowsN,Nat.cast_zero,zero_div] using hw) ho h.1.1.2
  simp only [northArea,Bool.and_eq_true,decide_eq_true_eq] at k
  refine ⟨k.1,?_⟩
  rw [Hat.weight,k.2,e]
  ring

theorem area_triple {g : Spec} {w : Window Triple} (h : weightsOK g = true)
    (hw : w ∈ windowsF g) (ho : w.Ok tripleY) : AreaF w := by
  simp only [weightsOK,Bool.and_eq_true] at h
  obtain ⟨n,k,e⟩ := sweep_window (y:=tripleY) (w:=w) (fun p => rfl) u_pos
    (by simpa only [windowsF,Nat.cast_zero,zero_div] using hw) ho h.1.2
  simp only [tripleArea,Bool.and_eq_true,decide_eq_true_eq] at k
  obtain ⟨a,b,c,d,f,_⟩ := k.2
  constructor <;> simp only [Hat.weight,a,b,c,d,f,e,Nat.cast_mul,Nat.cast_ofNat] <;> ring

#print axioms area_triple
end N18.Majority
