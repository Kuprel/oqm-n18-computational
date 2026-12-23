import N18.Radial.ChartTinyInspect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

def down (x : ℚ) : ℚ := (⌊x * 1000000000000⌋:ℚ) / 1000000000000

def arrange (p : Vector) : List Edge → List Pass
  | [] => []
  | e::es =>
      let ps := arrange p es
      let upper := max (1/1000000000000:ℚ) (max (dot e.v p) (dot e.w p))
      let b := min (down (e.high / upper)) ((ps.head?.map Pass.a).getD 100)
      let a := min b (down (e.low / upper))
      ⟨e,a,b⟩ :: ps

theorem arranged (p : Vector) (es : List Edge) : (arrange p es).map Pass.e = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [arrange,List.map_cons,ih]

def plan (p : Vector) (es : List Edge) (i : KeyId) :=
  arrange p (es.filter fun e => decide (0 < e.cap i))

def verify (p r : Vector) (es : List Edge) :=
  (List.finRange 22).all (fun i => decide (0 < p i ∧ 0 < r i) &&
    inspect p i (r i) 0 0 0 (plan p es i))

variable {p r : Vector} {es : List Edge} {d : Table → ℝ} {A : Set Table}
    {K : Rates}

theorem Covers.tests (h : Covers A d es) (v : verify p r es = true)
    (k : Axis) (a : ℝ) :
    Major (family es) (reward (flat p) d k a) (spread r k * a^2 / 2) := by
  have htest (i : KeyId) :=
    (Bool.and_eq_true ..).mp (List.all_eq_true.mp v i (List.mem_finRange i))
  have hp (i : Axis) : 0 < flat p i := by
    rw [flat]
    exact_mod_cast (of_decide_eq_true (htest i.1).1).1
  have hp' (j : Pass) (hj : j ∈ plan p es k.1) : j.e.Good d := by
    have he := List.mem_map_of_mem (f := Pass.e) hj
    rw [plan,arranged] at he
    exact h.good j.e (List.mem_filter.mp he).1
  have ht := inspect_major a k hp (of_decide_eq_true (htest k.1).1).2 (htest k.1).2 hp'
  let Z := {x | mark k x = 0}
  have hz : Major Z (reward (flat p) d k a) 0 :=
    Major.none (fun x hx => by simp [reward,share,show mark k x = 0 from hx])
  refine Major.widen (ht.pair hz ?_) (add_zero _).le
  rintro x ⟨e,he,hx⟩
  rcases lt_or_ge 0 (e.cap k.1) with e'|e'
  · have hm : e ∈ (plan p es k.1).map Pass.e := by
      rw [plan,arranged]
      exact List.mem_filter.mpr ⟨he,decide_eq_true e'⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact Or.inl ⟨j,hj,hx⟩
  right
  obtain ⟨R,rfl,_,hr⟩ := hx
  obtain ⟨t,ht',he'⟩ := interpolate hr
  exact le_antisymm (((h.good e he).mark_le R ht' he' k).trans
    (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast e') (slot_nn _ _))) (mark_nn _ _)

theorem Covers.reject (h : Covers A d es) (v : verify p r es = true)
    (ha : Obstruction K d A) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (row : ∀ i, quote K (spread r) i ≤ flat p i)
    (hm : Measurable d) (hi : Integrable d tableLaw) (hn : ∀ x, 0 ≤ d x) : False := by
  have hv (j : KeyId) := of_decide_eq_true
    ((Bool.and_eq_true ..).mp (List.all_eq_true.mp v j (List.mem_finRange j))).1
  have hp (i : Axis) : 0 < flat p i := by rw [flat]; exact_mod_cast (hv i.1).1
  have hr (i : Axis) : 0 < spread r i :=
    mul_pos (mean_pos _) (by exact_mod_cast (hv i.1).2)
  refine ha.paid hk hs hp hr row h.cap (share_int hp hm hi) hi
    (ae_of_all _ fun x => share_sum x (hn x)) ?_
  intro i a _ _
  have f := (mark_int i).const_mul a
  have g := share_int hp hm hi i
  have b := (h.tests v i a).integral (f.sub g).integrableOn h.covers
  unfold reward at b
  rw [integral_sub f.integrableOn g.integrableOn,integral_const_mul] at b
  unfold masses totals
  linarith only [b]

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
