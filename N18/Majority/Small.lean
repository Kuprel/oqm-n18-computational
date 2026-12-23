import N18.Majority.Bills

/-!
# The two price inequalities on a checked tilt

The northern price vector and the two kernel rows are paired with
the mass inside the cut. Only the demand outside it is charged.
-/
noncomputable section
namespace N18.Majority
open Harmonic (H M U Tilt h_pos m_pos u_pos)

def rowHit (f : Model) (x y : Vec) (i : Place) :=
  pairing (f.full false i) x + pairing (f.full true i) y

theorem price_due {δ : ℕ} {w : Quote} {x y : Bill}
    (h : priceOK δ w x y = true) {i : Place} (hi : i ∈ billed) :
    dues x i + dues y i ≤ 1+prob δ/rho i * mark w i := by
  have q := of_decide_eq_true (List.all_eq_true.mp h i hi)
  have hq : (((lookup x i:ℤ):ℝ)+((lookup y i:ℤ):ℝ)-6*(U:ℝ)*H)*M*reserveN i ≤
      6*(U:ℝ)*δ*weightDen*((w i.1).corner i.2:ℝ) := by exact_mod_cast q
  have hp : 0 < (reserveN i:ℝ) := Nat.cast_pos.mpr (in_billed hi).2.2
  have hm : 0 < (weightDen:ℝ) := by norm_num [weightDen]
  have := h_pos
  have := m_pos
  have := u_pos
  unfold dues prob rho mark
  field_simp
  linarith only [hq]

theorem bid_charge (m : Model) (s : Bool) (δ : ℕ) (w : Quote) (i : Place) (x : Vec) :
    pairing (bid m s δ i w) x =
      (if s then 0 else pairing (mark w) x) + prob δ/rho i * pairing (m.full s i) x := by
  rw [bid,pairing_add]
  cases s <;> simp [charge,pairing,Finset.mul_sum,mul_assoc]

theorem matches_prices {p : Vertex} {g : Spec} {t : Tilt} {hs : Witness} {x y : List Strip}
    (h : Matches p g t x y) (ok : accept p g t hs = true) {i : Place} (hi : i ∈ billed) :
    due x + due y + pairing (mark hs.tag) (inside x) +
      prob g.delta/rho i * rowHit p.law (inside x) (inside y) i ≤
      1 + prob g.delta/rho i * mark hs.tag i := by
  let a := payNorth p.law g t hs.tag hs.data
  let r := limits (trans (cells (matS p.law))) (scan (running a.book))
  let b := paySouth p g t hs.tag r
  have hq : priceOK g.delta hs.tag a.bill b.bill = true := (Bool.and_eq_true ..).mp ok |>.2
  refine le_trans ?_ (price_due hq hi)
  have hx : due x + pairing (bid p.law false g.delta i hs.tag) (inside x) ≤ dues a.bill i := by
    dsimp only [a]
    rw [north_eq,h.north]
    exact book_price _ _ _ hi _ _ _ h.safeN
  have hy : due y + pairing (bid p.law true g.delta i hs.tag) (inside y) ≤ dues b.bill i := by
    dsimp only [b]
    rw [south_eq,h.south]
    exact book_price _ _ _ hi _ _ _ h.safeF
  simp only [bid_charge,Bool.false_eq_true,↓reduceIte,zero_add] at hx hy
  unfold rowHit
  linarith only [hx,hy]

#print axioms matches_prices
end N18.Majority
