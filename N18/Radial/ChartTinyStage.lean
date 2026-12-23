import N18.Radial.ChartTinyOrientation

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole Ledger

variable {S : Strip} {p : Vector} {i : KeyId} {r q m b : ℚ} {js : List Pass} {d : Table → ℝ}

theorem inspect_ok (h : Pole.inspect p i r q m b js = true) (g : ∀ j ∈ js, Good S d j.e) :
    Admits r q m b (js.map fun j => j.row i) ∧ ∀ j ∈ js, j.check p = true := by
  induction js generalizing q m b with
  | nil =>
    have hv : m^2 ≤ r*b := of_decide_eq_true h
    exact ⟨by rw [List.map_nil,Admits]; exact_mod_cast hv,by simp⟩
  | cons j js ih =>
    rw [Pole.inspect,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨hc,hd⟩,hn⟩ := h
    obtain ⟨h₀,h₁,h₂⟩ := of_decide_eq_true hd
    have gj := g j (List.mem_cons_self ..)
    obtain ⟨ok,check⟩ := ih hn (fun k hz => g k (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,Admits]
    refine ⟨⟨ordered gj hc i h₀,by exact_mod_cast h₁,?_,?_⟩,?_⟩
    · rw [j.row_mass]
      simp only [Pass.row]
      exact_mod_cast h₂
    · rw [price_end gj,j.row_mass,row_fee gj,← Rat.cast_add,← Rat.cast_add]
      exact ok
    · exact List.forall_mem_cons.mpr ⟨hc,check⟩

def group (S : Strip) (js : List Pass) := {x | ∃ j ∈ js, x ∈ region S j.e}

theorem inspect_major {R : Vector} (a : ℝ) (k : Axis)
    (hp : ∀ j, 0 < Pole.flat p j) (hr : (0:ℚ) < R k.1)
    (h : Pole.inspect p k.1 (R k.1) 0 0 0 js = true) (g : ∀ j ∈ js, Good S d j.e) :
    Major (group S js) (bonus p d k a) (Pole.spread R k * a^2 / 2) := by
  obtain ⟨ok,check⟩ := inspect_ok h g
  have hm := Major.list (A := group S js) (S := fun j : Pass => region S j.e)
    (c := fun j => mean k.2 * (j.row k.1).excess a / 2) js
    (fun j hj => major (g j hj) (check j hj) k a hp) (fun _ hx => hx)
  refine hm.widen ?_
  have u : value (js.map fun j => j.row k.1) a ≤ (R k.1:ℝ)*a^2 := by
    simpa using ok.support (by exact_mod_cast hr) a
  have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (mean_pos k.2).le) (show (0:ℝ) ≤ 2 by norm_num)
  rw [Pole.spread,mul_assoc]
  refine le_trans (le_of_eq ?_) hv
  simp only [value,List.map_map,Function.comp_def]
  clear h g ok check hm u hv
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add,add_div]


def field (S : Strip) (es : List Edge) := {x | ∃ e ∈ es, x ∈ region S e}

theorem tests {es : List Edge} {r : Vector} (h : ∀ e ∈ es, Good S d e) (v : verify p r es = true)
    (k : Axis) (a : ℝ) :
    Major (field S es) (bonus p d k a) (Pole.spread r k * a^2 / 2) := by
  have htest (i : KeyId) :=
    (Bool.and_eq_true ..).mp (List.all_eq_true.mp v i (List.mem_finRange i))
  have hp (i : Axis) : 0 < Pole.flat p i := by
    rw [Pole.flat]
    exact_mod_cast (of_decide_eq_true (htest i.1).1).1
  have hp' (j : Pass) (hj : j ∈ Pole.plan p es k.1) : Good S d j.e := by
    have he := List.mem_map_of_mem (f := Pass.e) hj
    rw [Pole.plan,arranged] at he
    exact h j.e (List.mem_filter.mp he).1
  have ht := inspect_major a k hp (of_decide_eq_true (htest k.1).1).2 (htest k.1).2 hp'
  let Z := {x | mid k x = 0}
  have hz : Major Z (bonus p d k a) 0 := by
    apply Major.none
    intro x hx
    have hc : cost p d k x = mid k x * (d x / bill mark (Pole.flat p) x) := by
      unfold cost share mid
      ring
    rw [bonus,hc,show mid k x = 0 from hx]
    simp only [mul_zero,zero_mul,sub_zero,le_refl]
  refine Major.widen (ht.pair hz ?_) (add_zero _).le
  rintro x ⟨e,he,hx⟩
  rcases lt_or_ge 0 (e.cap k.1) with e'|e'
  · have hm : e ∈ (Pole.plan p es k.1).map Pass.e := by
      rw [Pole.plan,arranged]
      exact List.mem_filter.mpr ⟨he,decide_eq_true e'⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact Or.inl ⟨j,hj,hx⟩
  right
  exact (h e he).absent k e' hx

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
