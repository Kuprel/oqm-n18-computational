import N18.Radial.ChartMidAtlas

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Book

def collect {n k : ℕ} (f : Fin n → Ledger k) :=
  Fin.foldl n (fun x i => x.add (f i)) (Ledger.empty k)

end Book

namespace Prices

variable {w : Site} {Ω : Set (V 89)} {s b : Bool} {k n : ℕ}

theorem changeValue {E : Set Frame} {P Q : Quad 89}
    (h : Prices w Ω s b E P) (eq : ∀ p, P.value p = Q.value p) :
    Prices w Ω s b E Q := by
  intro p hz hp
  rw [← eq]
  exact h p hz hp

theorem collect (hw : w.Valid) (E : Fin n → Set Frame) (m : ∀ i, MeasurableSet (E i))
    (D : Ledger k → Quad 89)
    (z : ∀ p, (D (Ledger.empty k)).value p = 0)
    (a : ∀ A B p, (D (A.add B)).value p = (D A).value p + (D B).value p)
    (f : Fin n → Ledger k) (h : ∀ i, Prices w Ω s b (E i) (D (f i))) :
    Prices w Ω s b (⋃ i, E i) (D (Book.collect f)) := by
  unfold Book.collect
  induction n with
  | zero =>
    rw [Set.iUnion_of_empty]
    exact (empty w Ω s b).changeValue fun p => by rw [Quad.zero_value]; exact (z p).symm
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    have g := ih (fun i => E i.castSucc) (fun i => m i.castSucc)
      (fun i => f i.castSucc) (fun i => h i.castSucc)
    have e : (⋃ i, E i) ⊆ (⋃ i : Fin n, E i.castSucc) ∪ E (Fin.last n) := by
      refine Set.iUnion_subset ?_
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Set.subset_union_right
      · exact (Set.subset_iUnion (fun i : Fin n => E i.castSucc) j).trans Set.subset_union_left
    exact (g.combine (h _) hw (m _) e).changeValue fun p => by rw [Quad.add_value,a]

theorem localSum (hw : w.Valid) (E : Fin n → Set Frame) (m : ∀ i, MeasurableSet (E i))
    (X : Rect k 89) (f : Fin n → Ledger k)
    (h : ∀ i, Prices w Ω s b (E i) ((Book.decode (f i)).compose X)) :
    Prices w Ω s b (⋃ i, E i) ((Book.decode (Book.collect f)).compose X) := by
  exact collect hw E m (fun A => (Book.decode A).compose X)
    (by simp only [Book.decode_empty,Quad.compose_value,Quad.zero_value,implies_true])
    (by simp only [Book.decode_add,Quad.compose_value,Quad.add_value,implies_true]) f h

theorem globalSum (hw : w.Valid) (E : Fin n → Set Frame) (m : ∀ i, MeasurableSet (E i))
    (f : Fin n → Ledger 89) (h : ∀ i, Prices w Ω s b (E i) (Book.decode (f i))) :
    Prices w Ω s b (⋃ i, E i) (Book.decode (Book.collect f)) := by
  exact collect hw E m Book.decode (by simp only [Book.decode_empty,Quad.zero_value,implies_true])
    (by simp only [Book.decode_add,Quad.add_value,implies_true]) f h

end Prices

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
