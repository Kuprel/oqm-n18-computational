import N18.Radial.ChartMomentPrice

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k m : ℕ}

theorem l1_nonneg (x : V n) : 0 ≤ l1 x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem discrepancy {K J : Rect n n} {δ : ℝ} (hd : 0 ≤ δ)
    (err : ∀ i j, |J i j - K i j| ≤ δ) {x z : V n} (hx : l1 x ≤ 16) (hz : l1 z ≤ 16) :
    cross J x z - cross K x z ≤ 256*δ := by
  refine (dominated err x z).trans ?_
  have g := l1_nonneg x
  have h := l1_nonneg z
  exact (show δ*l1 x*l1 z ≤ δ*16*16 by gcongr).trans_eq (by ring)

namespace Split
variable (F : Split n k m)

/-- The checks at the two ends of a mass interval can use different lists
of radii, directions and dual witnesses. -/
theorem band {x : V n} {cost l h R η ε : ℝ}
    (hs : ∀ i j, F.K i j = F.K j i) (hn : 0 ≤ ε)
    (he : ∀ i j, |F.K i j - model F.U F.D F.q F.l i j| ≤ ε)
    (hx : l1 x ≤ 16) (hb : l1 F.b ≤ 16)
    (hR : Real.sqrt (normSq (pull F.U (x-F.b))) ≤ R)
    (ht : inner F.q x ∈ Icc l h)
    (hl : F.Test x cost l R η) (hh : F.Test x cost h R η) :
    cross F.K x x/2 - cost ≤ 512*ε-η := by
  have b := F.enclose hs hn he hx hb
  have t := F.between x ht
  have e : max (F.signed x l) (F.signed x h) ≤ cost-η := by
    apply max_le
    · linarith only [F.endpoint hl hR]
    · linarith only [F.endpoint hh hR]
  linarith only [b,t.trans e]

/-- Correct for both the initial rounding of the kernel and the change in
the incidence vector when using the complementary cut. -/
theorem orient {x z : V n} {J : Rect n n} {δ mass a : ℝ}
    (hd : 0 ≤ δ) (err : ∀ i j, |J i j - F.K i j| ≤ δ)
    (hx : l1 x ≤ 16) (hz : l1 z ≤ 16) (dual : Bool)
    (u : cross F.K x x/2 - (if dual then cross F.K x z - mass else mass) ≤ a) :
    cross J x x/2 - (if dual then cross J x z - mass else mass) ≤ 384*δ+a := by
  have e := discrepancy hd err hx hx
  have d := discrepancy (K:=J) (J:=F.K) hd (fun i j => by
    rw [abs_sub_comm]; exact err i j) hx hz
  cases dual <;> simp only [Bool.false_eq_true,if_false,if_true] at u ⊢ <;>
    linarith only [u,e,d,hd]

end Split

end Moment
end
end N18.Interpolation.Shells
