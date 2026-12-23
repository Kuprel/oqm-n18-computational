import N18.Harmonic.Spans

/-!
# The projection at a latitude, tilt, and bias vertex
-/
noncomputable section
namespace N18.Harmonic

theorem Ray.bounds {r : Ray} (h : r.Valid) : |r.X| ≤ 1 ∧ |r.Y| ≤ 1 := by
  have aux (x : ℕ) (hx : x ≤ 2*U) : |unitCoord x| ≤ 1 := by
    have hc : (x:ℝ) ≤ 2*U := by exact_mod_cast hx
    rw [unitCoord,abs_div,abs_of_pos u_pos,div_le_one u_pos,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) x]
  exact ⟨aux _ h.1,aux _ h.2⟩

theorem between_floor (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  refine ⟨floor_bound _ hb,(div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr ?_⟩
  have h : a ≤ (a/b+1)*b := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ b]
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    omega
  exact_mod_cast h

theorem scaled_price_top {g : Beam} {a y b x : ℝ}
    (ha : (g.a:ℝ) ≤ a ∧ a ≤ (g.a:ℝ)+1)
    (hy : (g.c:ℝ) ≤ y ∧ y ≤ (g.b:ℝ)+1)
    (hb : (g.l:ℝ) ≤ b ∧ b ≤ (g.l:ℝ)+1) (hx : |x| ≤ 1)
    (s : Bool) :
    quoteAt s b (a+y*x) ≤ H * price s g x := by
  have ht : |a+y*x| ≤ g.top x + 2 := by
    have h1 : (g.a:ℝ)+g.b*x ≤ g.top x :=
      (le_max_left ..).trans (le_max_left ..)
    have h2 : -((g.a:ℝ)+g.b*x) ≤ g.top x :=
      (le_max_right ..).trans (le_max_left ..)
    have h3 : (g.a:ℝ)+g.c*x ≤ g.top x := le_max_right ..
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    rw [abs_le]
    rcases le_total 0 x with h|h
    · constructor
      · linarith only [ha.1,h1,h2,Nat.cast_nonneg (α:=ℝ) g.a,
          mul_nonneg ((Nat.cast_nonneg (α:=ℝ) g.c).trans hy.1) h]
      · linarith only [ha.2,h1,hr,mul_le_mul_of_nonneg_right hy.2 h]
    · constructor
      · linarith only [ha.1,h2,hl,mul_le_mul_of_nonpos_right hy.2 h]
      · linarith only [ha.2,h3,mul_le_mul_of_nonpos_right hy.1 h]
  have hz := le_max_left (0:ℝ) (g.top x + 2 - g.l)
  have hz' := le_max_right (0:ℝ) (g.top x + 2 - g.l)
  rw [price,mul_div_cancel₀ _ h_pos.ne',quoteAt,← max_add_add_right]
  cases s <;> simp only [sg,Bool.false_eq_true,↓reduceIte] <;>
    apply max_le <;> linarith only [hb.1,hb.2,hz,hz',ht]

def tiltX (t : Tilt) : ℝ := (t.t:ℝ)/U
def tiltY (t : Tilt) : ℝ := (t.h:ℝ)/U

def demand (j : Bool) (D c s t h z y x : ℝ) :=
  quoteAt j (c*z) (t*z+s*h*y*D*x)

theorem vertex_price {m : Bool} {l : Law} (hl : Law.check m l = true)
    (t : Tilt) (p : Lat) {s y : ℝ} (hs : l.lower ≤ s ∧ s ≤ l.upper)
    (hy : p.bottom ≤ y ∧ y ≤ p.top) {x : ℝ} (hx : |x| ≤ 1) (j : Bool) :
    demand j (dil m) l.C s (tiltX t) (tiltY t) p.Z y x ≤ price j (beam l t p) x := by
  have hv : l.dil = dilNum m := by
    simp only [Law.check,Bool.and_eq_true,decide_eq_true_eq] at hl
    exact hl.1.2.2.2.1
  have hd := zero_le_one.trans (dil_lower m)
  have ht : 0 ≤ tiltY t := by unfold tiltY;positivity
  have hy' : 0 ≤ p.bottom := by unfold Lat.bottom;positivity
  have hs' : 0 ≤ l.lower := by unfold Law.lower;positivity
  have lo := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hs.1 ht) hy.1 hy' (mul_nonneg (hs'.trans hs.1) ht)) hd) h_pos.le
  have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hs.2 ht) hy.2 (hy'.trans hy.1)
      (mul_nonneg ((hs'.trans hs.1).trans hs.2) ht)) hd) h_pos.le
  let g := beam l t p
  have ax : (g.a:ℝ) ≤ H*(tiltX t*p.Z) ∧ (H:ℝ)*(tiltX t*p.Z) ≤ (g.a:ℝ)+1 := by
    have h := between_floor (p.z*t.t*H) (by decide : 0 < U*U)
    push_cast at h
    rw [show (H:ℝ)*(tiltX t*p.Z) = (p.z:ℝ)*t.t*H/(U*U) by unfold tiltX Lat.Z;ring]
    exact h
  have bx : (g.l:ℝ) ≤ H*(l.C*p.Z) ∧ (H:ℝ)*(l.C*p.Z) ≤ (g.l:ℝ)+1 := by
    have h := between_floor (p.z*l.c*H) (by decide : 0 < U*M)
    push_cast at h
    rw [show (H:ℝ)*(l.C*p.Z) = (p.z:ℝ)*l.c*H/(U*M) by unfold Law.C prob Lat.Z;ring]
    exact h
  have cy : (g.c:ℝ) ≤ H*(s*tiltY t*y*dil m) ∧
      (H:ℝ)*(s*tiltY t*y*dil m) ≤ (g.b:ℝ)+1 := by
    have e := between_floor (p.lo*t.h*l.sl*l.dil*H) (by decide : 0 < U*U*U*10000)
    have f := between_floor (p.hi*t.h*l.sh*l.dil*H) (by decide : 0 < U*U*U*10000)
    push_cast at e f
    refine ⟨e.1.trans (le_trans (le_of_eq ?_) lo),hi.trans (le_trans (le_of_eq ?_) f.2)⟩
    · unfold Lat.bottom Law.lower tiltY dil
      rw [hv]
      ring
    · unfold Lat.top Law.upper tiltY dil
      rw [hv]
      ring
  apply le_of_mul_le_mul_left _ h_pos
  refine le_trans (le_of_eq ?_) (scaled_price_top ax cy bx hx j)
  unfold demand quoteAt
  rw [mul_add,mul_max_of_nonneg _ _ h_pos.le,show ∀ x : ℝ, (H:ℝ)*|x| = |(H:ℝ)*x| by
    intro x;rw [abs_mul,abs_of_pos h_pos]]
  ring_nf

def Dir.reflect (d : Dir) (x : ℝ) := if d.flip then -x else x

def Due (j : Bool) (l : Law) (d : Dir) (p : Lat) (r : Ray) :=
  price j (beam l d.pt p) (d.reflect r.X)

theorem reflected_price {m : Bool} {l : Law} (hl : Law.check m l = true)
    (d : Dir) (p : Lat) {s y : ℝ} (hs : l.lower ≤ s ∧ s ≤ l.upper)
    (hy : p.bottom ≤ y ∧ y ≤ p.top) {r : Ray} (hr : r.Valid) (j : Bool) :
    demand j (dil m) l.C s d.T d.B p.Z y r.X ≤ Due j l d p r := by
  have hx : |d.reflect r.X| ≤ 1 := by
    unfold Dir.reflect
    split <;> simpa only [abs_neg] using (Ray.bounds hr).1
  refine le_trans (le_of_eq ?_) (vertex_price hl d.pt p hs hy hx j)
  unfold demand quoteAt
  congr 2
  have h := abs_neg (tiltX d.pt * p.Z + s * tiltY d.pt * y * dil m * d.reflect r.X)
  cases ht : d.negT <;> cases hh : d.negH <;>
    simp [Dir.T,Dir.B,Dir.x,Dir.y,tiltX,tiltY,Dir.reflect,Dir.flip,ht,hh] at h ⊢ <;>
    first | exact h | (congr 1;ring1) | rw [← h];congr 1;ring

variable {l a : Law} {c s t h : ℝ} {xs : List Dir}

def Between.fee (b : Between l a c s) (v : Through xs t h) (j : Bool) (p : Lat) (r : Ray) :=
  b.u.avg (v.u.avg (Due j l v.p p r) (Due j l v.q p r))
    (v.u.avg (Due j a v.p p r) (Due j a v.q p r))

theorem direction_price {m : Bool} (hl : Law.check m l = true) (v : Through xs t h)
    (p : Lat) {y : ℝ} (hs : l.lower ≤ s ∧ s ≤ l.upper)
    (hy : p.bottom ≤ y ∧ y ≤ p.top) {r : Ray} (hr : r.Valid) (j : Bool) :
    demand j (dil m) l.C s t h p.Z y r.X ≤ v.u.avg (Due j l v.p p r) (Due j l v.q p r) := by
  refine le_trans ?_ (v.u.mono (reflected_price hl _ _ hs hy hr j)
    (reflected_price hl _ _ hs hy hr j))
  unfold demand
  refine le_trans ?_ (quote_mixed ..)
  rw [v.u.same,v.u.add,v.u.mul,v.u.mul,v.u.mul,v.u.mul,v.u.const_mul,v.t_eq,v.h_eq]
  unfold quoteAt
  apply add_le_add_left
  apply max_le_max le_rfl
  rw [show v.r*t*p.Z+s*(v.r*h)*y*dil m*r.X =
     v.r*(t*p.Z+s*h*y*dil m*r.X) by ring,abs_mul,abs_of_pos (lt_of_lt_of_le zero_lt_one v.ge)]
  exact le_mul_of_one_le_left (abs_nonneg _) v.ge

theorem fee_bound {m : Bool} (hl : Law.check m l = true) (ha : Law.check m a = true)
    (b : Between l a c s) (v : Through xs t h) (p : Lat) {y : ℝ}
    (hy : p.bottom ≤ y ∧ y ≤ p.top) {r : Ray} (hr : r.Valid) (j : Bool) :
    demand j (dil m) c s t h p.Z y r.X ≤ b.fee v j p r := by
  refine le_trans ?_ (b.u.mono (direction_price hl v p b.left hy hr j)
    (direction_price ha v p b.right hy hr j))
  unfold demand
  refine le_trans ?_ (quote_mixed ..)
  rw [b.u.mul,b.u.add,b.u.same,b.u.mul,b.u.mul,b.u.mul,b.u.mul,b.c_eq,b.s_eq]

#print axioms fee_bound

end N18.Harmonic
