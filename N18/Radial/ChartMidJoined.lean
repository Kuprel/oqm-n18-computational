import N18.Radial.ChartMidMove

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Book

variable {n k m : ℕ}

theorem add_packed (P Q : Quad (k+1)) (i j : Fin (k+1)) :
    (P.add Q).packed i j = P.packed i j + Q.packed i j := by
  simp only [Quad.packed,Quad.add]
  split_ifs <;> ring

theorem oriented_pullback (A : Ledger (n+1)) (dual : Bool) (z : Fin n → ℤ)
    (v : V n) (h : ∀ i, (z i:ℝ) = v i*zden) (B : Block n (k+1))
    (i j : Fin (k+1)) :
    (((decode A).orient dual v).compose (augment dual (shellReal B))).packed i j * normDen =
      ((orient dual z A).project (prepend dual B) i j:ℝ) := by
  rw [← pullback,prepend_eq,orient_eq dual z v A h,inflate_compose,inflate_entry,
    normDen,Int.cast_mul,mul_assoc]

theorem joined_eq (Y : Block m (k+1)) (X : Block n (k+1)) (b : Fin n → ℤ)
    (A : Ledger (n+1)) (dual : Bool) (z : Fin n → ℤ) (v : V n)
    (h : ∀ i, (z i:ℝ) = v i*zden) (B : Block n (k+1)) (i j : Fin (k+1)) :
    ((((decode A).orient dual v).compose (augment dual (shellReal B))).add
      (Quad.fee (shellReal Y) (doubled X) (fun i => price (b i)))).packed i j * normDen =
      (Mat.read (joined Y X b A dual z B) i j:ℝ) := by
  rw [add_packed,add_mul,oriented_pullback A dual z v h,fee_eq,joined,Mat.read_save,
    Mat.project_eq,Int.cast_add]

theorem certify {Y : Block m (k+1)} {X B : Block n (k+1)} {b : Fin n → ℤ}
    {A : Ledger (n+1)} {dual : Bool} {z : Fin n → ℤ} {v : V n}
    (h : ∀ i, (z i:ℝ) = v i*zden) {q : ℝ} {a c : ℤ}
    (g : (a:ℝ) ≤ q*normDen) (e : Mat.upper (joined Y X b A dual z B) a c) :
    ((((decode A).orient dual v).compose (augment dual (shellReal B))).add
      (Quad.fee (shellReal Y) (doubled X) (fun i => price (b i)))).Ceiling q := by
  rw [Mat.upper_eq] at e
  exact ⟨_,_,_,_,norm_pos,joined_eq Y X b A dual z v h B,g,e⟩

end Book

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
