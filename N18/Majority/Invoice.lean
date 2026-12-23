import N18.Majority.Marks

/-!
# The compressed price sums

The summary retains the first two angular moments when a price
alone covers the demand. In the intermediate case one must still
take a maximum for each possible first endpoint.
-/
noncomputable section
namespace N18.Majority
open Harmonic (H U M Ray total total_mul total_add total_eq h_pos u_pos)

def potential (b : Summary) (p : Coeff) : ℤ :=
  b.base*U + addPrice p b + b.live.foldl (fun t r => t+extraAt p r) 0

theorem live_shift (p : Coeff) (l : List Rest) (s : ℤ) :
    l.foldl (fun t r => t+extraAt p r) s =
    s + l.foldl (fun t r => t+extraAt p r) 0 := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons,zero_add]
    rw [ih (s+_), ih (extraAt p a),add_assoc]

theorem ray_ceiling {r : Ray} (hr : r.Valid) (p : Coeff) :
    p.val r ≤ p.size*U := by
  have help (a : ℤ) (x : ℕ) (h : x ≤ 2*U) :
      a*((x:ℤ)-U) ≤ (a.natAbs:ℤ)*U := by
    have e : |(x:ℤ)-U| ≤ (U:ℤ) := by rw [abs_le];omega
    rw [Int.natCast_natAbs]
    exact (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left e (abs_nonneg _)))
  unfold Coeff.val Coeff.size
  linarith only [help p.b _ hr.1,help p.c _ hr.2]

theorem record_bound (q : Item) (l w : ℤ) (b : Summary) (p : Coeff)
    (hp : p.size ≤ l) (h : q.node.ray.Valid) (hn : 0 ≤ p.val q.node.ray) :
    max ((q.cost:ℤ)*U) (w*U+p.val q.node.ray) + potential b p ≤
      potential (record q l w b) p := by
  have hu := show 0 ≤ (U:ℤ) by positivity
  simp only [record]
  split
  · rename_i e
    have le := mul_le_mul_of_nonneg_right e hu
    rw [max_eq_right (le.trans (le_add_of_nonneg_right hn))]
    simp only [potential,addPrice,Coeff.val,Int.natCast_add,Int.natCast_one]
    exact le_of_eq (by ring)
  · split
    · simp only [potential,List.foldl_cons,zero_add]
      rw [live_shift p b.live (extraAt _ _)]
      simp only [extraAt]
      have em := le_max_right (0:ℤ) (p.val q.node.ray - ((q.cost:ℤ)-w)*U)
      have ep := le_max_left (0:ℤ) (p.val q.node.ray - ((q.cost:ℤ)-w)*U)
      simp only [addPrice]
      rw [← max_add_add_right]
      exact max_le (by linarith only [ep]) (by linarith only [em])
    · rename_i e
      have le := (ray_ceiling h p).trans
        (mul_le_mul_of_nonneg_right (hp.trans (not_lt.mp e)) hu)
      rw [max_eq_left (by linarith only [le])]
      simp only [potential,addPrice]
      exact le_of_eq (by ring)

theorem maxPrice_ge {i : Place} (hi : i ∈ billed) (v : Place → Coeff) :
    (v i).size ≤ maxPrice v := by
  suffices aux : ∀ (l : List Place) (a : ℤ), (v i).size ≤ a ∨ i ∈ l →
      (v i).size ≤ l.foldl (fun t j => max t (v j).size) a from aux _ _ (.inr hi)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro a h
    apply ih
    rcases h with h|h
    · exact .inl (h.trans (le_max_left ..))
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inl (le_max_right ..)
      · exact .inr h

def lineCost (s : Bool) (f : Coeff) (q : Item) : ℤ :=
  if s then 0 else up (f.val q.node.ray) U

def subtotal (s : Bool) (f p : Coeff) (q : Item) : ℤ :=
  max ((q.cost:ℤ)*U) (lineCost s f q * U+p.val q.node.ray)

theorem collect_bound (s : Bool) (f p : Coeff) (l : ℤ) (a : List Pick)
    (hl : p.size ≤ l) (h : ∀ q ∈ a, q.raw.node.ray.Valid ∧ 0 ≤ p.val q.raw.node.ray) :
    total a (fun q => (subtotal s f p q.raw:ℝ)) ≤
      (potential (collect s l f (a.map Pick.raw)) p:ℝ) := by
  let step := fun b (q : Pick) => record q.raw l (lineCost s f q.raw) b
  suffices aux : ∀ b, total a (fun q => (subtotal s f p q.raw:ℝ)) + potential b p ≤
      (potential (a.foldl step b) p:ℝ) by
    rw [collect,List.foldl_map]
    simpa only [show potential ⟨0,0,0,0,[]⟩ p = 0 by simp [potential,addPrice],
      Int.cast_zero,add_zero,step,lineCost] using aux ⟨0,0,0,0,[]⟩
  induction a with
  | nil => simp
  | cons q a ih =>
    intro b
    obtain ⟨hr,hn⟩ := h q List.mem_cons_self
    have he : (subtotal s f p q.raw:ℝ) + potential b p ≤ (potential (step b q) p:ℝ) := by
      exact_mod_cast record_bound q.raw l (lineCost s f q.raw) b p hl hr hn
    rw [Harmonic.total_cons,List.foldl_cons,add_comm _ (total _ _),add_assoc]
    exact (add_le_add le_rfl he).trans (ih (fun y hy => h _ (List.mem_cons_of_mem q hy)) _)

end N18.Majority
