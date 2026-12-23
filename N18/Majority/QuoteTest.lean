import N18.Majority.Invoice

/-!
# The price bound for one row
-/
noncomputable section
namespace N18.Majority
open Harmonic (H U M Ray total total_mul total_add total_eq total_mono h_pos u_pos)

def bid (m : Model) (s : Bool) (δ : ℕ) (i : Place) (w : Quote) : Vec :=
  (if s then 0 else mark w) + charge m s δ i

theorem pairing_add (a b x : Vec) :
    pairing (a+b) x = pairing a x + pairing b x := by
  simp [pairing,add_mul,Finset.sum_add_distrib]

theorem in_billed {i : Place} (hi : i ∈ billed) :
    i.1.val < 13 ∧ i.1.val ≠ 0 ∧ 0 < reserveN i := by
  simp only [billed,northPlaces,List.mem_filter,decide_eq_true_eq,bne_iff_ne] at hi
  obtain ⟨⟨_,ha⟩,hb⟩ := hi
  refine ⟨ha,hb,?_⟩
  have all : ∀ k : Fin 13, k.val ≠ 0 → 0 < knotN.get k := by decide +kernel
  have hk := all ⟨i.1.val,ha⟩ hb
  simp only [reserveN,dif_pos ha]
  exact Nat.mul_pos (by decide) (lt_min (by decide) hk)

theorem line_bound (m : Model) (s : Bool) (δ : ℕ) {i : Place} (hi : i ∈ billed)
    (w : Quote) {b : Strip} (hz : 0 < b.z.span) {p : Pick} (hp : p.Ok) :
    let k := interp b.z (ker s m δ i)
    let f := interp b.z w
    0 ≤ k.val p.raw.node.ray ∧
    pairing (bid m s δ i w) (b.feat p) ≤
      ((lineCost s f p.raw:ℝ)*U+k.val p.raw.node.ray)/(U*H) := by
  dsimp only
  obtain ⟨hn,hk⟩ := charge_bounds m s δ (in_billed hi).2.2 hz hp
  have hv := hn.trans hk
  rw [le_div_iff₀ h_pos,zero_mul,le_div_iff₀ u_pos,zero_mul] at hv
  refine ⟨by exact_mod_cast hv,?_⟩
  rw [bid,pairing_add,add_div,div_mul_eq_div_div,div_mul_eq_div_div,mul_div_cancel_right₀ _ u_pos.ne']
  refine add_le_add ?_ hk
  cases s
  · exact (mark_bound w hz hp).trans (div_le_div_of_nonneg_right (up_int _ (by decide : 0<U)).1 h_pos.le)
  · simp [lineCost,pairing]

theorem subtotal_bound (m : Model) (s : Bool) (δ : ℕ) {i : Place} (hi : i ∈ billed)
    (w : Quote) {b : Strip} (hz : 0 < b.z.span) {p : Pick} (hp : p.Ok) :
    let k := interp b.z (ker s m δ i)
    let f := interp b.z w
    p.cost*p.part + pairing (bid m s δ i w) (b.feat p)*(1-p.part) ≤
      (subtotal s f k p.raw:ℝ)/(U*H) := by
  dsimp only
  let k := interp b.z (ker s m δ i)
  let f := interp b.z w
  have hl : (p.raw.cost:ℝ)*U ≤ (subtotal s f k p.raw:ℝ) := by
    exact_mod_cast (le_max_left ((p.raw.cost:ℤ)*U) (lineCost s f p.raw*U+k.val p.raw.node.ray))
  have hr : (lineCost s f p.raw:ℝ)*U+k.val p.raw.node.ray ≤ (subtotal s f k p.raw:ℝ) := by
    exact_mod_cast (le_max_right ((p.raw.cost:ℤ)*U) (lineCost s f p.raw*U+k.val p.raw.node.ray))
  have hc : p.cost ≤ (subtotal s f k p.raw:ℝ)/(U*H) := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hl (mul_pos u_pos h_pos).le)
    rw [div_mul_eq_div_div,mul_div_cancel_right₀ _ u_pos.ne']
    rfl
  have v := (line_bound m s δ hi w hz hp).2.trans
      (div_le_div_of_nonneg_right hr (mul_pos u_pos h_pos).le)
  refine (add_le_add (mul_le_mul_of_nonneg_right hc hp.pos)
    (mul_le_mul_of_nonneg_right v (sub_nonneg.mpr hp.le))).trans_eq ?_
  ring

def ask (v : Vec) (b : Strip) (p : Pick) :=
  p.cost*p.part + pairing v (b.feat p)*(1-p.part)

theorem full_vector {α : Type} {n : ℕ} (f : Fin n → α) : (Vector.ofFn f).get = f := by
  funext k
  simp

theorem strip_bound (m : Model) (s : Bool) (δ : ℕ) {i : Place} (hi : i ∈ billed)
    (w : Quote) {b : Strip} (hb : b.Ok) :
    let e := priceAt b.z (kernels s m δ)
    let u := collect s (maxPrice (lookup e)) (interp b.z w) b.row.items
    b.avg (ask (bid m s δ i w) b) ≤
      (b.z.w:ℝ)*invoice b.points.length u (lookup e i)/(6*U*H) := by
  let e := priceAt b.z (kernels s m δ)
  let k := interp b.z (ker s m δ i)
  let f := interp b.z w
  let u := collect s (maxPrice (lookup e)) f b.row.items
  have ek : lookup e i = k := by
    simp only [e,priceAt,kernels,k,lookup_fill,full_vector]
  have he : k.size ≤ maxPrice (lookup e) := ek ▸ maxPrice_ge hi (lookup e)
  have hw : ∀ p ∈ b.points, p.raw.node.ray.Valid ∧ 0 ≤ k.val p.raw.node.ray :=
    fun p h => ⟨(hb.good p h).valid,(line_bound m s δ hi w hb.span (hb.good p h)).1⟩
  have hc : total b.points (fun p => (subtotal s f k p.raw:ℝ)) ≤ (potential u k:ℝ) :=
    collect_bound s f k _ _ he hw
  have a : total b.points (ask (bid m s δ i w) b) ≤ (potential u k:ℝ)/(U*H) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hc (mul_pos u_pos h_pos).le)
    rw [div_eq_mul_inv,← total_mul]
    refine total_mono b.points fun p h => ?_
    rw [← div_eq_mul_inv]
    exact subtotal_bound m s δ hi w hb.span (hb.good p h)
  have hq : 0 < (b.points.length:ℝ) := Nat.cast_pos.mpr hb.pos
  have c : (potential u k:ℝ)/(b.points.length*U) ≤ (invoice b.points.length u k:ℝ) := by
    simpa only [Nat.cast_mul,invoice,potential] using
      (up_int (potential u k) (Nat.mul_pos hb.pos (by decide : 0 < U))).1
  change _ ≤ (b.z.w:ℝ)*invoice b.points.length u (lookup e i)/(6*U*H)
  rw [ek]
  refine (mul_le_mul_of_nonneg_right a b.scale_nn).trans (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg b.z.w))
      (by positivity)))
  unfold Strip.scale Hat.weight
  have := u_pos
  have := h_pos
  field_simp

end N18.Majority
