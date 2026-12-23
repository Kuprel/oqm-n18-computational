import N18.Harmonic.Fund

/-!
# Longitude features and the upper demand

The recorded coordinates include a shift of one. The verifier multiplies
the magnitude of the first coordinate by each radius. Rounding two
projections and bias down at scale H, then allowing three units in the
absolute value, gives an upper bound for both demands.
-/
noncomputable section
namespace N18.Harmonic
open Fast

def unitCoord (x : ℕ) : ℝ := ((x:ℝ)-U)/U
def Ray.X (r : Ray) := unitCoord r.x
def Ray.Y (r : Ray) := unitCoord r.y
def Ray.Valid (r : Ray) : Prop := r.x ≤ 2*U ∧ r.y ≤ 2*U

def sg (s : Bool) : ℝ := if s then -1 else 1
def phi (x y : ℝ) (i : SignPair) := (1+sg i.1*x)*(1+sg i.2*y)/4
def angular (r : Ray) := phi r.X r.Y

theorem coord_real {x : ℕ} (hx : x ≤ 2*U) (s : Bool) :
    1+sg s*unitCoord x = (coord x s:ℝ)/U := by
  cases s <;> simp only [sg,coord,unitCoord,Bool.false_eq_true,↓reduceIte,Nat.cast_sub hx] <;>
    push_cast <;> rw [u_val] <;> ring

theorem angular_bound (r : Ray) (hr : r.Valid) (i : SignPair) :
    wh ((point r).f.get i) ≤ angular r i := by
  simp only [point,get_four,angular,phi,Ray.X,Ray.Y,coord_real hr.1,coord_real hr.2]
  refine (wh_scale _).trans ((div_le_div_of_nonneg_right
    (floor_bound _ (by decide : 0 < 4*U*U)) h_pos.le).trans_eq ?_)
  push_cast
  rw [u_val,h_val]
  ring

theorem sg_mul (r : Ray) (hr : r.Valid) : (point r).x.toNat ≤ H ∧
    r.X = sg (point r).neg * wh (point r).x := by
  have e : (point r).x.toNat = (r.x-U + (U-r.x))*100 := by
    apply word_eq
    have h := hr.1
    unfold U at *
    omega
  refine ⟨by rw [e]; have h := hr.1; unfold H U at *; omega,?_⟩
  rw [wh,e,Ray.X,unitCoord]
  simp only [point,sg,decide_eq_true_eq]
  split
  · rename_i h
    rw [Nat.sub_eq_zero_of_le h.le,zero_add,Nat.cast_mul,Nat.cast_sub h.le,u_val,h_val]
    push_cast
    ring
  · rename_i h
    rw [Nat.sub_eq_zero_of_le (not_lt.mp h),add_zero,Nat.cast_mul,Nat.cast_sub (not_lt.mp h),
      u_val,h_val]
    push_cast
    ring

theorem times_precision {a : ℕ} (ha : a ≤ 2*H) {x : W} (hx : x.toNat ≤ H) :
    let t := times a.toUInt64 x
    t.toNat ≤ 2*H ∧ (t.toNat : ℝ) ≤ (a:ℝ)*wh x ∧ (a:ℝ)*wh x ≤ (t.toNat : ℝ)+1 := by
  dsimp only
  have h : a.toUInt64.toNat = a := word_eq (ha.trans_lt (by decide))
  rw [times_exact (by rw [h];exact ha) (hx.trans (by omega)),h]
  refine ⟨(Nat.div_le_iff_le_mul_add_pred (by decide : 0 < H)).mpr ?_,?_⟩
  · exact (Nat.mul_le_mul ha hx).trans (Nat.le_add_right _ _)
  rw [wh,← mul_div_assoc,← Nat.cast_mul]
  exact ⟨floor_bound _ (by decide), (div_le_iff₀ h_pos).mpr (by
    have v : a*x.toNat ≤ (a*x.toNat/H+1)*H := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ H]
      have h' := Nat.div_add_mod (a*x.toNat) H
      have h'' := Nat.mod_lt (a*x.toNat) (by decide : 0 < H)
      omega
    exact_mod_cast v)⟩

def Beam.Valid (b : Beam) : Prop := b.a ≤ 2*H ∧ b.b ≤ 2*H ∧ b.c ≤ b.b ∧ b.l ≤ H

def Beam.top (b : Beam) (x : ℝ) :=
  max (max ((b.a:ℝ) + b.b*x) (-((b.a:ℝ) + b.b*x))) ((b.a:ℝ) + b.c*x)

def price (s : Bool) (b : Beam) (x : ℝ) : ℝ :=
  (max 0 (b.top x + 2 - b.l) + if s then 0 else 2*((b.l:ℝ)+1))/H

def shift (s : Bool) : ℝ := if s then 0 else 1

def value (b : Beam) (p : Point) : W :=
  let bx := times b.b.toUInt64 p.x
  if p.neg then max (cut b.a.toUInt64 (times b.c.toUInt64 p.x)) (cut bx b.a.toUInt64)
  else b.a.toUInt64+bx


private theorem cast_sub_le (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast h)

theorem value_bound {b : Beam} (hb : b.Valid) {r : Ray} (hr : r.Valid) :
    (value b (point r)).toNat ≤ 4*H ∧
    b.top r.X ≤ ((value b (point r)).toNat:ℝ)+1 := by
  obtain ⟨ha,hb',hc,_⟩ := hb
  obtain ⟨hp,hx⟩ := sg_mul r hr
  have hw := word_eq (ha.trans_lt (by decide : 2*H < 2^64))
  obtain ⟨h₁,h₂,h₃⟩ := times_precision hb' hp
  obtain ⟨_,h₄,_⟩ := times_precision (hc.trans hb') hp
  have v : (b.c:ℝ)*wh (point r).x ≤ (b.b:ℝ)*wh (point r).x :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (wh_nn _)
  simp only [value,hx,Beam.top,sg]
  split
  · rw [show ∀ a c : W, (max a c).toNat = max a.toNat c.toNat from UInt64.toNat_max]
    simp only [cut_nat,hw]
    refine ⟨by omega,?_⟩
    rw [Nat.cast_max]
    have left := (cast_sub_le b.a (times b.c.toUInt64 (point r).x).toNat).trans
      (le_max_left _ (((times b.b.toUInt64 (point r).x).toNat-b.a:ℕ):ℝ))
    have right := (cast_sub_le (times b.b.toUInt64 (point r).x).toNat b.a).trans
      (le_max_right (((b.a-(times b.c.toUInt64 (point r).x).toNat:ℕ)):ℝ) _)
    apply max_le
    · apply max_le
      · linarith only [left,h₄,v]
      · linarith only [right,h₃]
    · linarith only [left,h₄]
  · rw [add_eq (by rw [hw];unfold H at ha h₁;omega),hw,Nat.cast_add,one_mul]
    refine ⟨by omega,max_le (max_le ?_ ?_) ?_⟩
    · linarith only [h₃]
    · have h₀ : 0 ≤ (b.a:ℝ)+b.b*wh (point r).x :=
        add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (wh_nn _))
      linarith only [h₀,h₃]
    · linarith only [h₃,v]

theorem price_bound (s : Bool) {b : Beam} (hb : b.Valid) {r : Ray} (hr : r.Valid) :
    price s b r.X + shift s ≤ wh ((target s b).eval (point r)) := by
  let q := value b (point r)
  let z := cut (q+3) b.l.toUInt64
  have hq : q.toNat ≤ 4*H := (value_bound hb hr).1
  have h₁ : b.top r.X ≤ (q.toNat:ℝ)+1 := (value_bound hb hr).2
  have hl := hb.2.2.2
  have he : z.toNat = q.toNat + 3 - b.l := by
    rw [show z = cut (q+3) b.l.toUInt64 by rfl,cut_nat, add_eq,word_eq]
    · rfl
    · exact hl.trans_lt (by decide)
    · change q.toNat + 3 < 2^64
      unfold H at hq
      omega
  have hz : max 0 (b.top r.X+2-b.l) ≤ (z.toNat:ℝ) := by
    refine max_le (Nat.cast_nonneg _) ?_
    rw [he]
    refine le_trans ?_ (cast_sub_le _ _)
    push_cast
    linarith only [h₁]
  change price s b r.X + shift s ≤
    wh (z + (if s then 0 else (H+2*(b.l+1)).toUInt64))
  cases s
  · simp only [price,shift,wh,Bool.false_eq_true,↓reduceIte]
    have hw : H + 2*(b.l+1) < 2^64 := by unfold H at *;omega
    rw [add_eq (by rw [word_eq hw];unfold H at *;omega),word_eq hw]
    push_cast
    rw [h_val]
    linarith only [hz]
  · simp only [price,shift,wh,↓reduceIte,add_zero,UInt64.add_zero]
    exact div_le_div_of_nonneg_right hz h_pos.le


def feature (z : Lat) (r : Ray) (i : Ix) := feat angular z r i

def mean (g : Grid) (i : Ix) := expect g (fun z r => feature z r i)

def moment (g : Grid) (x : Lat → Ray → ℝ) (i : Ix) :=
  expect g (fun z r => feature z r i * x z r)

def ask (g : Grid) (l : Law) (t : Tilt) (s : Bool) (x : Lat → Ray → ℝ) :=
  expect g (fun z r => price s (beam l t z) r.X * x z r)

def Good (g : Grid) (x : Lat → Ray → ℝ) :=
  ∀ z ∈ g.lat, ∀ r ∈ g.lon, 0 ≤ x z r ∧ x z r ≤ 1

structure Safe (g : Grid) (l : Law) (t : Tilt) : Prop where
  size : 0 < g.lon.length ∧ g.lon.length < 2^64
  rays : ∀ r ∈ g.lon, r.Valid
  beams : ∀ z ∈ g.lat, (beam l t z).Valid

theorem book_alloc {n : ℕ} {g : Grid} {l : Law} {t : Tilt}
    (hg : Safe g l t) (u : Book (n+1)) (s : Bool) {x : Lat → Ray → ℝ}
    (hx : Good g x)
    (hok : (paid (g.lon.map point) (g.lat.map (slice s l t)) u).ok = true) :
    Alloc (rates u) (fund (paid (g.lon.map point) (g.lat.map (slice s l t)) u).book)
      (mean g) (moment g x) (expect g (fun z r => (price s (beam l t z) r.X + shift s)*x z r)) :=
  paid_alloc g hg.size u s l t angular x (fun z r => price s (beam l t z) r.X + shift s)
    (fun y hy => angular_bound y (hg.rays y hy)) hx
    (fun z hz y hy => price_bound s (hg.beams z hz) (hg.rays y hy)) hok

end N18.Harmonic
