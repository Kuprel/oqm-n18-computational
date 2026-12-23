import N18.Harmonic.Hats

/-!
# The two grid integrations
The result of a successful call to `Fast.paid` is a feasible allocation
with the advertised lower bounds, simultaneously for all coordinates.
-/
noncomputable section
namespace N18.Harmonic
open Fast

def expect (g : Grid) (f : Lat → Ray → ℝ) : ℝ :=
  total g.lat fun z => total g.lon (f z) * (z.weight/g.lon.length)

def feat (f : Ray → SignPair → ℝ) (z : Lat) (r : Ray) (i : Ix) := f r i.2 * z.hat i.1

theorem total_mul {α : Type} (l : List α) (f : α → ℝ) (r : ℝ) :
    total l (fun a => f a*r) = total l f * r := by
  induction l <;> simp [*,add_mul]

theorem total_add {α : Type} (l : List α) (f g : α → ℝ) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [total_cons,ih]
    ring

theorem total_mul_left {α : Type} (l : List α) (f : α → ℝ) (r : ℝ) :
    total l (fun a => r*f a) = r * total l f := by
  induction l <;> simp [*,mul_add]

theorem total_eq {α : Type} (l : List α) {f g : α → ℝ} (h : ∀ y ∈ l, f y = g y) :
    total l f = total l g := by rw [total,total, List.map_congr_left h]

variable {n : ℕ}
theorem single_deposit (g : Grid) (hsize : 0 < g.lon.length ∧ g.lon.length < 2^64)
    (u : Book (n+1)) (a : Paid (n+1)) (s : Bool) (l : Law) (t : Tilt) (z : Lat)
    (f : Ray → SignPair → ℝ) (x b : Ray → ℝ)
    (hf : ∀ y ∈ g.lon, ∀ i, wh ((point y).f.get i) ≤ f y i)
    (hx : ∀ y ∈ g.lon, 0 ≤ x y ∧ x y ≤ 1)
    (hb : ∀ y ∈ g.lon, b y ≤ wh ((target s (beam l t z)).eval (point y)))
    (hok : (deposit (g.lon.map point) g.lon.length.toUInt64 u a (slice s l t z)).ok = true) :
    a.ok = true ∧ ∃ lo, Alloc (rates u) lo
      (fun i => total g.lon (fun r => feat f z r i) * (z.weight/g.lon.length))
      (fun i => total g.lon (fun r => feat f z r i*x r) * (z.weight/g.lon.length))
      (total g.lon (fun y => b y*x y) * (z.weight/g.lon.length)) ∧
    ∀ k i, fund (deposit (g.lon.map point) g.lon.length.toUInt64 u a (slice s l t z)).book k i ≤
      fund a.book k i + lo k i := by
  let line := blend (u.get z.j.castSucc) (u.get z.j.succ)
    (z.left*H/z.span).toUInt64 (z.right*H/z.span).toUInt64
  let y := tally line (target s (beam l t z)) (g.lon.map point)
  change (a.ok && y.ok) = true at hok
  obtain ⟨ha,hy⟩ := (Bool.and_eq_true _ _).mp hok
  have A := tally_alloc line (target s (beam l t z)) g.lon f x b hf hx hb hy
  have B := (alloc_hat A z (rates u) (blend_le u z)).scale
    (div_nonneg z.weight_nn (Nat.cast_nonneg g.lon.length))
  refine ⟨ha,_,?_,fun k i => posts_le a.book z y.bins hsize.1 hsize.2 k i⟩
  simpa only [feat, mul_right_comm _ (z.hat _),total_mul] using B

theorem paid_alloc (g : Grid) (hsize : 0 < g.lon.length ∧ g.lon.length < 2^64)
    (u : Book (n+1)) (s : Bool) (l : Law) (t : Tilt)
    (f : Ray → SignPair → ℝ) (x b : Lat → Ray → ℝ)
    (hf : ∀ y ∈ g.lon, ∀ i, wh ((point y).f.get i) ≤ f y i)
    (hx : ∀ z ∈ g.lat, ∀ y ∈ g.lon, 0 ≤ x z y ∧ x z y ≤ 1)
    (hb : ∀ z ∈ g.lat, ∀ y ∈ g.lon, b z y ≤ wh ((target s (beam l t z)).eval (point y)))
    (hok : (paid (g.lon.map point) (g.lat.map (slice s l t)) u).ok = true) :
    Alloc (rates u) (fund (paid (g.lon.map point) (g.lat.map (slice s l t)) u).book)
      (fun i => expect g (fun z r => feat f z r i))
      (fun i => expect g (fun z r => feat f z r i * x z r))
      (expect g (fun z r => b z r * x z r)) := by
  unfold paid at *
  rw [List.foldl_map,List.length_map] at *
  refine fold_pay g.lat _ _ Paid.ok (fun a => fund a.book) (rates u)
    (fun z i => total g.lon (fun r => feat f z r i) * (z.weight/g.lon.length))
    (fun z i => total g.lon (fun r => feat f z r i*x z r) * (z.weight/g.lon.length))
    (fun z => total g.lon (fun r => b z r*x z r) * (z.weight/g.lon.length)) ?_ ?_ hok
  · simp [fund]
  · intro a z hz h
    exact single_deposit g hsize u a s l t z f (x z) (b z) hf (hx z hz) (hb z hz) h

end N18.Harmonic
