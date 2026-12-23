import N18.Radial.ChartTinyZone

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

/-- Precompute a single polynomial table per chart. -/
def store (D : Ball.Data) : Circle → Slopes :=
  let a := Slopes.pack .axis D
  let b := Slopes.pack .zero D
  let c := Slopes.pack .half D
  let d := Slopes.pack .outer D
  fun k => match k with
    | .axis => a
    | .zero => b
    | .half => c
    | .outer => d

theorem store_eq (D : Ball.Data) (C : Circle) : store D C = Slopes.pack C D := by
  cases C <;> rfl

namespace Zone
variable (Z : Zone)

def edge (step : ℚ) (P : Circle → Slopes) : Edge :=
  let m := Z.floor step (P Z.C)
  ⟨Z.C.straight,Z.b,Z.l,Z.u,cache (height Z.C.straight Z.b Z.l),
    cache (height Z.C.straight Z.b Z.u),Z.radius Z.l*m,Z.radius Z.u*m⟩

theorem good {S : Source} {step : ℚ} {d : Table → ℝ} (h : Endpoint S step d)
    (hv : Z.valid = true) : (Z.edge step (store S.data)).Good d := by
  obtain ⟨ok,al⟩ := (Bool.and_eq_true ..).mp hv
  obtain ⟨lt,hl,hu⟩ := of_decide_eq_true ok
  have nn : 0 ≤ Z.floor step (store S.data Z.C) := le_max_left _ _
  refine ⟨lt,al,cache_eq _,cache_eq _,mul_nonneg hl nn,mul_nonneg hu nn,?_⟩
  intro R hR t ht he
  change Hats.height R = line Z.l Z.u t at he
  have ht' : t ∈ Icc 0 1 := ⟨ht.1.le,ht.2.le⟩
  have hz : |Hats.height R| ≤ 1 := by simpa [Hats.height] using zed_bound R
  have hc := Z.floor_ok S step ht' he hz
  have hw := h.lower R hR Z.C.straight Z.b Z.choice
  rw [he,Z.factorized] at hw
  rw [he] at hc
  have hr : 0 ≤ line (Z.radius Z.l) (Z.radius Z.u) t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (by exact_mod_cast hl))
      (mul_nonneg ht.1.le (by exact_mod_cast hu))
  have hx := mul_le_mul_of_nonneg_left hc hr
  rw [mul_max_of_nonneg _ _ hr,mul_zero] at hx
  refine le_trans ?_ (hx.trans (max_le (h.nn _) hw))
  simp only [edge,Rat.cast_mul,store_eq]
  apply le_of_eq
  unfold line
  ring

end Zone

def series (D : Ball.Data) (step : ℚ) (zs : List Zone) :=
  let P := store D
  zs.map fun Z => Z.edge step P

def continuousChain : ℚ → List Zone → Bool
  | a,[] => decide (a = 1)
  | a,Z::zs => decide (a = Z.l) && continuousChain Z.u zs

def selected (s b : Bool) (zs : List Zone) :=
  zs.filter fun Z => decide ((s,b) = (Z.C.straight,Z.b))

def complete (zs : List Zone) : Bool :=
  zs.all Zone.valid &&
    ([true,false].all fun s => [true,false].all fun b =>
      continuousChain 0 (selected s b zs))

theorem continuousChain_ok {zs : List Zone} {a : ℚ} {z : ℝ}
    (h : continuousChain a zs = true) (hz : z ∈ Ioo (a:ℝ) 1)
    (hne : ∀ q : ℚ, z ≠ q) :
    ∃ Z ∈ zs, z ∈ Ioo (Z.l:ℝ) Z.u := by
  induction zs generalizing a with
  | nil =>
    have he : a = 1 := of_decide_eq_true h
    rw [he,Rat.cast_one] at hz
    exact (hz.1.not_ge hz.2.le).elim
  | cons Z zs ih =>
    obtain ⟨e,h⟩ := (Bool.and_eq_true ..).mp h
    rcases lt_or_gt_of_ne (hne Z.u) with he|he
    · rw [of_decide_eq_true e] at hz
      exact ⟨Z,List.mem_cons_self ..,hz.1,he⟩
    obtain ⟨w,hw,hw'⟩ := ih h ⟨he,hz.2⟩
    exact ⟨w,List.mem_cons_of_mem _ hw,hw'⟩

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
