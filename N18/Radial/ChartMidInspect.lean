import N18.Radial.ChartMidRoundTap

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate Chart.Lattice

namespace Whole

structure Part (G : Layout) (k m : ℕ) where
  a : ℤ
  d : ℤ
  scalar : ℤ
  Y : Mat m (k+1)
  bids : Quilt.Marks G

variable {k m : ℕ} {G : Layout}

def inspect (F : Factor k m) (X : Quilt.Boxes G) (dual : Bool)
    (J : Reference) (η : ℚ) (P : Part G k m) :=
  let Y := Mat.read P.Y
  let H := Aggregate.move P.a (Mat.read F.U) (Mat.read F.D) Y
  let B := priceI J (Mat.read H)
  let A := together (Quilt.due X P.bids dual (Mat.read B))
  let Q := joined Y (Mat.read H) F.b.get A dual z (Mat.read B)
  Mat.upper Q (threshold J η k P.a P.d) (multiplier P.scalar)

def success (A : Split 88 k m) (w : Site) (dual : Bool) (t η a d : ℝ) :=
  ∃ (δ : ℝ) (Y : Rect m (k+1)) (B : Rect 88 (k+1))
      (Q : Bool → Bool → Quad 89),
    0 ≤ δ ∧
    (∀ i j, |A.affine dual total t a Y i j - B i j| ≤ δ) ∧
    (∀ s b, Prices w (points dual B) s b Set.univ (Q s b)) ∧
    ((((Prices.sum4 Q).orient dual total).compose (augment dual B)).add
      (Quad.fee Y (A.response a Y) A.b)).Ceiling
      (A.base t + (a*a-d*d)/2 - η - 16*((k+1:ℝ)*δ))

theorem inspect_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    (r : Quilt.ready (Quilt.sheet G w n)) {F : Factor k m}
    {dual : Bool} {t η : ℚ} {P : Part G k m}
    (h : inspect F (Quilt.sheet G w n) dual (start (data w) F dual t) η P) :
    success (split w F) w dual t (marginQ η) (price P.a) (price P.d) := by
  let Y := Mat.read P.Y
  let H := Aggregate.move P.a (Mat.read F.U) (Mat.read F.D) Y
  let B := Mat.read (priceI (start (data w) F dual t) (Mat.read H))
  let X := Quilt.due (Quilt.sheet G w n) P.bids dual B
  refine ⟨price 1,shellReal Y,shellReal B,(fun a b => Book.decode (X (a,b))),
    by norm_num [price,priceUnit],affine_round w F dual t P.a Y,?_,?_⟩
  · exact fun s b => Quilt.total_price hw ht hn r P.bids dual B (s,b)
  · have e : Book.doubled (Mat.read H) =
        (split w F).response (price P.a) (shellReal Y) := Book.move_eq rfl rfl P.a Y
    rw [← Book.together_eq X,← e]
    exact Book.certify z_eq (threshold_le w F dual t η P.a P.d k) h

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
