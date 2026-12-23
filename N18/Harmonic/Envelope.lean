import N18.Harmonic.Lines

/-!
# Computing the two maxima on a latitude
-/
namespace N18.Harmonic.Tiny

theorem isum_mul {α : Type} (l : List α) (a : Int) (f : α → Int) :
    isum l (fun x => a*f x) = a*isum l f := by
  induction l with
  | nil => simp [isum]
  | cons b bs ih =>
    simp only [isum,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]

theorem isum_const {α : Type} (l : List α) (a : Int) :
    isum l (fun _ => a) = a*l.length := by
  induction l with
  | nil => simp [isum]
  | cons b bs ih =>
    simp only [isum,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
      at *
    rw [ih];ring

def rise (b : Beam) := 2*((b.l:Int)+1)

def fixed (b : Beam) (x : Int) (s : Bool) :=
  height (lines b) x + (if s then 0 else rise b*U)

def fullFee (q : Curve) (v w : Offer) (k : Int) (b : Beam) (z : Lat) (y : Ray) : Int :=
  max (k*fixed b (X y) false) ((upper q (interp v z)).eval (X y)) +
  max (k*fixed b (X y) true) ((upper q (interp w z)).eval (X y))

private theorem combine (u v k h r : Int) :
    k*(2*h+r) + max 0 (u-k*r-k*h) + max 0 (v-k*h) =
      max (k*(h+r)) u + max (k*h) v := by
  have e : k*(2*h+r) = k*(h+r)+k*h := by ring
  have a : u-k*r-k*h = u-k*(h+r) := by ring
  rw [e,a]
  omega

theorem evaluate_eq (q : Curve) (v w : Offer) (k : Int) (f : Law) (u : Tilt)
    {tree : Tree} (ht : tree.Valid) (z : Lat) :
    evaluate q v w k (cell f u tree z) =
      isum tree.rays (fullFee q v w k (beam f u z) z) * z.w := by
  let b := beam f u z
  let n := upper q (interp v z)
  let s := upper q (interp w z)
  let a := {n with a := n.a-k*rise b*U}
  change (k*(2*baseCost (pieces tree b) + rise b*U*tree.stats.count) +
    extra (pieces tree b) a k + extra (pieces tree b) s k) * z.w = _
  rw [baseCost_eq ht,Tree.size ht,extra_eq ht,extra_eq ht,← isum_const,← isum_mul,
    ← isum_add,← isum_mul,← isum_add,← isum_add]
  apply congrArg (· * (z.w:Int))
  apply isum_congr
  intro r _
  have e : a.eval (X r) = n.eval (X r) - k*(rise b*U) := by
    dsimp only [a,Poly.eval]
    ring
  rw [e,combine]
  simp only [fullFee,fixed,Bool.false_eq_true,↓reduceIte,add_zero]
  rfl

theorem row_eq (q : Curve) (f : Law) (g : Grid) (δ : ℕ) (w : Offer) (i : Ix) (t : Tilt)
    {tree : Tree} (ht : tree.Valid) (hr : tree.rays = g.lon) :
    row q f δ w i (g.lat.map (cell f t tree)) =
      isum g.lat (fun z => isum g.lon (fullFee q (terms f δ w i false)
        (terms f δ w i true) (multiplier i) (beam f t z) z)*z.w) := by
  unfold row rowSum
  rw [isum_fold,Int.zero_add]
  have e (s : Bool) : (Vector.ofFn (terms f δ w i s)).get = terms f δ w i s := by
    funext k
    simp
  rw [e false,e true]
  unfold isum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  exact (evaluate_eq _ _ _ _ _ _ ht _).trans (by rw [hr];rfl)

end N18.Harmonic.Tiny
