import N18.Radial.ChartTinyPass

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole
open Ledger

/-- Verify all endpoint and interior controls, accumulating mass
and twice the integrated price from the first interval onwards. -/
def inspect (p : Vector) (i : KeyId) (r : ℚ) : ℚ → ℚ → ℚ → List Pass → Bool
  | _,m,b,[] => decide (m^2 ≤ r*b)
  | q,m,b,j::js =>
      j.check p && decide (q ≤ j.a ∧ m^2 ≤ r*b ∧
        m*(m+j.mass i) ≤ r*(b+j.a*j.mass i)) &&
        inspect p i r j.b (m+j.mass i) (b+j.fee i) js

variable {p : Vector} {i : KeyId} {r q m b : ℚ} {js : List Pass} {d : Table → ℝ}

theorem inspect_ok (h : inspect p i r q m b js = true) (g : ∀ j ∈ js, j.e.Good d) :
    Admits r q m b (js.map fun j => j.row i) ∧ ∀ j ∈ js, j.check p = true := by
  induction js generalizing q m b with
  | nil =>
    have hv : m^2 ≤ r*b := of_decide_eq_true h
    exact ⟨by rw [List.map_nil,Admits]; exact_mod_cast hv,by simp⟩
  | cons j js ih =>
    rw [inspect,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨hc,hd⟩,hn⟩ := h
    obtain ⟨h₀,h₁,h₂⟩ := of_decide_eq_true hd
    have gj := g j (List.mem_cons_self ..)
    obtain ⟨ok,check⟩ := ih hn (fun k hz => g k (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,Admits]
    refine ⟨⟨Pass.ordered gj hc i h₀,by exact_mod_cast h₁,?_,?_⟩,?_⟩
    · rw [j.row_mass]
      simp only [Pass.row]
      exact_mod_cast h₂
    · rw [Pass.price_end gj,j.row_mass,Pass.row_fee gj,← Rat.cast_add,← Rat.cast_add]
      exact ok
    · exact List.forall_mem_cons.mpr ⟨hc,check⟩

def region (js : List Pass) := {x | ∃ j ∈ js, x ∈ j.e.region}

theorem inspect_major {R : Vector} (a : ℝ) (k : Axis)
    (hp : ∀ j, 0 < flat p j) (hr : (0:ℚ) < R k.1)
    (h : inspect p k.1 (R k.1) 0 0 0 js = true) (g : ∀ j ∈ js, j.e.Good d) :
    Major (region js) (reward (flat p) d k a) (spread R k * a^2 / 2) := by
  obtain ⟨ok,check⟩ := inspect_ok h g
  have hm := Major.list (A := region js) (S := fun j : Pass => j.e.region)
    (c := fun j => mean k.2 * (j.row k.1).excess a / 2) js
    (fun j hj => Pass.major (g j hj) (check j hj) k a hp) (fun _ hx => hx)
  refine hm.widen ?_
  have u : value (js.map fun j => j.row k.1) a ≤ (R k.1:ℝ)*a^2 := by
    simpa using ok.support (by exact_mod_cast hr) a
  have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (mean_pos k.2).le) (show (0:ℝ) ≤ 2 by norm_num)
  rw [spread,mul_assoc]
  refine le_trans (le_of_eq ?_) hv
  simp only [value,List.map_map,Function.comp_def]
  clear h g ok check hm u hv
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add,add_div]

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
