import N18.Radial.ChartTinyLimited

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


abbrev Holds (S : Strip) (d : Table → ℝ) (e : Edge) := ∃ v, (Block.mk e v).Good S d

def allows (j : Pass) := 0 ≤ j.a ∧ j.a ≤ j.b ∧ j.a ≤ j.e.low ∧ j.b ≤ j.e.high

def run : ℚ → List Pass → Bool
  | _,[] => true
  | q,j::js => decide (q ≤ j.a ∧ 0 ≤ j.a ∧ j.a ≤ j.b ∧ j.a ≤ j.e.low ∧ j.b ≤ j.e.high) &&
    run j.b js

def inspect (i : KeyId) (c r : ℚ) : ℚ → ℚ → List Pass → Bool
  | m,b,[] => decide (m^2 ≤ r*b)
  | m,b,j::js => decide (m^2 ≤ r*b) &&
     (decide (c ≤ m) || (decide (m*(m+j.mass i) ≤ r*(b+j.a*j.mass i)) &&
        inspect i c r (m+j.mass i) (b+j.fee i) js))

def ask (i : KeyId) (c : ℚ) : ℚ → ℚ → List Pass → ℚ
  | m,b,[] => max (1/1000000000000) (m^2/b)
  | m,b,j::js => if c ≤ m then max (1/1000000000000) (m^2/b)
    else max (max (m^2/b) (m*(m+j.mass i)/(b+j.a*j.mass i)))
      (ask i c (m+j.mass i) (b+j.fee i) js)

def arrange : List Edge → List Pass
  | [] => []
  | e::es =>
    let ps := arrange es
    let b := min e.high ((ps.head?.map Pass.a).getD 100)
    ⟨e,min b e.low,b⟩ :: ps

theorem arranged (es : List Edge) : (arrange es).map Pass.e = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [arrange,List.map_cons,ih]

variable {S : Strip} {d : Table → ℝ} {j : Pass} {js : List Pass} {q m b c r : ℚ}

theorem price_end (g : Holds S d j.e) (i : KeyId) :
    (j.row i).price (j.row i).L = j.b := by
  obtain ⟨_,g⟩ := g
  have u : (0:ℝ) < j.e.width := by exact_mod_cast sub_pos.mpr g.width
  rw [Ledger.Row.price,Pass.row,div_mul_cancel₀ _ u.ne']
  ring

theorem row_fee (g : Holds S d j.e) (i : KeyId) :
    (j.row i).fee (j.row i).L = (j.fee i:ℝ) := by
  rw [Ledger.Row.fee,price_end g,j.row_mass,Pass.fee,Rat.cast_mul,Rat.cast_add]
  rfl

theorem entry (g : Holds S d j.e) (h : allows j) (i : KeyId) (hq : q ≤ j.a) :
    (j.row i).Ordered q := by
  obtain ⟨_,g⟩ := g
  have u : (0:ℝ) < j.e.width := by exact_mod_cast sub_pos.mpr g.width
  have hv : (j.a:ℝ) ≤ j.b := by exact_mod_cast h.2.1
  exact ⟨by simp only [Pass.row]; exact_mod_cast g.cap i,by simp only [Pass.row]; exact_mod_cast hq,
    div_nonneg (sub_nonneg.mpr hv) u.le,u.le⟩

theorem run_ok (i : KeyId) (h : run q js = true) (g : ∀ j ∈ js, Holds S d j.e) :
    ordered q (js.map fun j => j.row i) ∧ ∀ j ∈ js, allows j := by
  induction js generalizing q with
  | nil => exact ⟨trivial,by simp⟩
  | cons j js ih =>
    obtain ⟨h,k⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨hq,ha⟩ := of_decide_eq_true h
    obtain ⟨ok,rest⟩ := ih k (fun y hy => g _ (List.mem_cons_of_mem _ hy))
    have gj := g j (List.mem_cons_self ..)
    exact ⟨⟨entry gj ha i hq,by rw [price_end gj]; exact ok⟩,
      List.forall_mem_cons.mpr ⟨ha,rest⟩⟩

theorem inspect_ok (i : KeyId) (h : inspect i c r m b js = true)
    (o : ordered q (js.map fun j => j.row i)) (g : ∀ j ∈ js, Holds S d j.e) :
    licensed c r q m b (js.map fun j => j.row i) := by
  induction js generalizing q m b with
  | nil =>
    have hv : m^2 ≤ r*b := of_decide_eq_true h
    rw [List.map_nil,licensed]
    exact_mod_cast hv
  | cons j js ih =>
    rw [inspect,Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true] at h
    rw [List.map_cons,licensed]
    refine ⟨o.1,by exact_mod_cast (of_decide_eq_true h.1),?_⟩
    rcases h.2 with e|⟨u,v⟩
    · exact Or.inl ⟨by exact_mod_cast (of_decide_eq_true e),o.2⟩
    refine Or.inr ⟨?_,?_⟩
    · rw [j.row_mass]
      simp only [Pass.row]
      exact_mod_cast of_decide_eq_true u
    have gj := g j (List.mem_cons_self ..)
    have f := o.2
    rw [price_end gj] at f
    rw [price_end gj,j.row_mass,row_fee gj,← Rat.cast_add,← Rat.cast_add]
    exact ih v f (fun y hy => g _ (List.mem_cons_of_mem _ hy))

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
