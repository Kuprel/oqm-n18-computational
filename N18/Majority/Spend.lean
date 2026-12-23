import N18.Majority.Samples

/-!
# Large cuts for arbitrary fractions of the sampled labels

A feasible allocation is built from the recorded lower bounds.
There is no need to assume that successive heights are ordered.
-/
noncomputable section
namespace N18.Majority
open Harmonic (H U M SignPair wh wh_nn wh_mono wh_sub wh_d wh_scale h_pos total total_mul
  rate eval_bound choose_bound increment_rate fold_pay Alloc shift Tilt)
open Harmonic.Fast
variable {n : ℕ}

theorem single_cost (a : Line (n+1)) (south : Bool) (v : Tally (n+1)) (q : Item)
    (h : (visitCost a south v q).ok = true)
    {f : SignPair → ℝ} (hf : ∀ i, wh (q.node.pt.f.get i) ≤ f i)
    {c x : ℝ} (hc : c ≤ wh (if south then q.cost else H+q.cost).toUInt64) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    v.ok = true ∧ ∃ lo, Alloc (rate a) lo f (fun i => f i*x) (c*x) ∧
      ∀ j i, rate (visitCost a south v q).bins j i ≤ rate v.bins j i + lo j i := by
  let p := q.node.pt
  let target := (if south then q.cost else H+q.cost).toUInt64
  let s := chooseLevel a p target v.hint
  change (v.ok && s.ok) = true at h
  obtain ⟨hv,hs⟩ := Bool.and_eq_true _ _ |>.mp h
  have hw : s.w ≤ d := (choose_bound a p target v.hint hs).1
  have h₀ := wh_nn s.w
  have h₁ : wh s.w ≤ 1 := (wh_mono hw).trans_eq wh_d
  have f₀ : ∀ i, 0 ≤ f i := fun i => (wh_nn _).trans (hf i)
  have up (j : Fin (n+1)) : wh ((a.get j).eval p.f) ≤ ∑ i, rate a j i * f i :=
    (eval_bound _ _).trans <| Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (wh_nn _)
  have pay : c ≤ wh s.w * (∑ i, rate a s.i i * f i) +
      (1-wh s.w) * (∑ i, rate a s.j i * f i) :=
    (hc.trans (choose_bound a p target v.hint hs).2).trans
      (add_le_add (mul_le_mul_of_nonneg_left (up s.i) h₀)
        (mul_le_mul_of_nonneg_left (up s.j) (sub_nonneg.mpr h₁)))
  refine ⟨hv,_,Alloc.pair (rate a) s.i s.j f₀ hx hx' h₀ h₁ pay,?_⟩
  intro j i
  refine (increment_rate (increment v.bins s.i p.f s.w) s.j p.f (d-s.w) j i).trans ?_
  rw [wh_sub hw,wh_d,← add_assoc]
  refine add_le_add ((increment_rate _ _ _ _ _ _).trans (add_le_add le_rfl ?_)) ?_
  · split
    · exact mul_le_mul_of_nonneg_right (hf i) h₀
    · exact le_rfl
  · split
    · exact mul_le_mul_of_nonneg_right (hf i) (sub_nonneg.mpr h₁)
    · exact le_rfl


theorem Pick.Ok.cost_le {p : Pick} (h : p.Ok) (s : Bool) :
    p.cost + shift s ≤ wh (if s then p.raw.cost else H+p.raw.cost).toUInt64 := by
  have h₁ := h.size
  unfold Pick.cost wh
  cases s
  · rw [if_neg (by decide),word_eq (by unfold H at *; omega),Nat.cast_add,add_div,div_self h_pos.ne']
    exact (add_comm _ _).le
  · rw [if_pos rfl,word_eq (h₁.trans_lt (by decide))]
    simp [shift]

theorem tally_strip (a : Line (n+1)) (s : Bool) (b : Strip) (hb : b.Ok)
    (hok : (tallyCosts a s b.row.items).ok = true) :
    Alloc (rate a) (rate (tallyCosts a s b.row.items).bins)
      (fun i => total b.points (fun p => p.f i))
      (fun i => total b.points (fun p => p.f i * p.part))
      (total b.points (fun p => (p.cost+shift s)*p.part)) := by
  simp only [tallyCosts,Strip.row,List.foldl_map] at *
  refine fold_pay b.points _ _ Tally.ok (fun v => rate v.bins) (rate a)
    Pick.f (fun p i => p.f i*p.part) (fun p => (p.cost+shift s)*p.part) ?_ ?_ hok
  · simp [rate]
  · intro v p hp h
    have a' := hb.good p hp
    exact single_cost a s v p.raw h a'.lower (a'.cost_le s) a'.pos a'.le

theorem pay_strip (u : Volume (n+1)) (a : Ledger (n+1)) (s : Bool) (g : Field) (w : Quote)
    (b : Strip) (hb : b.Ok) (hok : (pay s g w u a b.row).ok = true) :
    a.ok = true ∧ ∃ lo, Alloc (rates u) lo
      (fun i => b.avg (fun p => b.feat p i))
      (fun i => b.avg (fun p => b.feat p i*p.part))
      (b.avg (fun p => (p.cost+shift s)*p.part)) ∧
    ∀ k i, fund (pay s g w u a b.row).book k i ≤ fund a.book k i + lo k i := by
  let z := b.z
  let line := blend (u.get z.j.castSucc) (u.get z.j.succ) z.left z.right
  let y := tallyCosts line s b.row.items
  change (a.ok && y.ok) = true at hok
  obtain ⟨ha,hy⟩ := (Bool.and_eq_true _ _).mp hok
  have A := tally_strip line s b hb hy
  have B := (alloc_hat A z (rates u) (blend_le u z)).scale b.scale_nn
  refine ⟨ha,(fun k i => rate y.bins k i.2 * z.hat i.1 * b.scale),?_,?_⟩
  · simpa only [Strip.avg,Strip.feat,mul_right_comm _ (b.z.hat _),total_mul,z,y] using B
  · intro k i
    have h := posts_le a.book z y.bins hb.pos hb.size k i
    simpa only [pay,Strip.row,List.length_map,Strip.scale,Hat.left,Hat.right,z,y,line] using h

def bookRows (s : Bool) (field : Field) (w : Quote) (u : Volume (n+1))
    (r : List Row) := r.foldl (pay s field w u) (start (n+1))

theorem pay_all (s : Bool) (field : Field) (w : Quote) (u : Volume (n+1)) {r : List Strip}
    (hr : Safe r) (h : (bookRows s field w u (r.map Strip.row)).ok = true) :
    Alloc (rates u) (fund (bookRows s field w u (r.map Strip.row)).book)
      (mass r) (outside r) (shifted s r) := by
  simp only [bookRows,List.foldl_map] at *
  refine fold_pay r _ _ Ledger.ok (fun v => fund v.book) (rates u)
    (fun b i => b.avg (fun p => b.feat p i))
    (fun b i => b.avg (fun p => b.feat p i * p.part))
    (fun b => b.avg (fun p => (p.cost+shift s)*p.part)) ?_ ?_ h
  · simp [fund,start]
  · intro a b hb h'
    exact pay_strip u a s field w b (hr _ hb) h'

end N18.Majority
