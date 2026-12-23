import N18.Harmonic.Separation
import N18.Harmonic.ShieldProof

/-! # Reflected vertices of the tilt mesh -/
noncomputable section
namespace N18.Harmonic

def Ray.mir (r : Ray) : Ray := ⟨2*U-r.x,r.y⟩

def Dir.turn (d : Dir) (r : Ray) := if d.flip then r.mir else r

def Dir.pivot (d : Dir) (i : Ix) : Ix :=
  (i.1, if d.flip then !i.2.1 else i.2.1,i.2.2)

def Dir.pull (d : Dir) (x : Fractions) : Fractions :=
  fun p r => x p (d.turn r)

theorem Dir.self (d : Dir) (i : Ix) : d.pivot (d.pivot i) = i := by
  simp only [pivot]
  split <;> simp

def Dir.perm (d : Dir) : Equiv.Perm Ix := ⟨d.pivot,d.pivot,d.self,d.self⟩

theorem reflect_checked {m : Bool} {q : List Ray} (h : angleCheck m q = true) :
    Angle.reflectOK q = true := by
  cases m <;> simp only [angleCheck,Bool.false_eq_true,↓reduceIte,Angle.oneCheck,Angle.twoCheck,
    Angle.centerOK,Bool.and_eq_true] at h
  · exact h.1.1.2
  · exact h.1.2.1.1.1.2

theorem ray_reverse {q : List Ray} (h : Angle.reflectOK q = true) : q.map Ray.mir = q.reverse := by
  let decode : ℤ × ℤ → Ray := fun z => ⟨(z.1+U).toNat,(z.2+U).toNat⟩
  have e (r : Ray) : decode (Tiny.X r,Tiny.Y r) = r := by
    simp [decode,Tiny.X,Tiny.Y]
  have f (r : Ray) : decode (-Tiny.X r,Tiny.Y r) = r.mir := by
    simp only [decode,Tiny.X,Tiny.Y,Ray.mir,sub_add_cancel,Int.toNat_natCast]
    congr 1
    omega
  have t := congrArg (List.map decode) (beq_iff_eq.mp h)
  simp only [List.map_map,Function.comp_def,e,f] at t
  change q.map Ray.mir = q.reverse.map id at t
  rwa [List.map_id] at t

variable {g : Grid} {m : Bool} (d : Dir)

theorem Dir.turn_in (h : Angle.reflectOK g.lon = true) {r : Ray} (hr : r ∈ g.lon) :
    d.turn r ∈ g.lon := by
  unfold turn
  split
  · have he := List.mem_map_of_mem (f:=Ray.mir) hr
    simpa only [ray_reverse h,List.mem_reverse] using he
  exact hr

theorem Dir.turn_self {r : Ray} (hr : r.Valid) : d.turn (d.turn r) = r := by
  unfold turn
  split
  · unfold Ray.mir
    simp only [Nat.sub_sub_self hr.1]
  rfl

theorem Dir.X {r : Ray} (hr : r.Valid) : (d.turn r).X = d.reflect r.X := by
  unfold turn reflect
  split
  · simp only [Ray.X,unitCoord,Ray.mir,Nat.cast_sub hr.1,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rfl

theorem Dir.Y (r : Ray) : (d.turn r).Y = r.Y := by unfold turn;split <;> rfl

theorem Dir.pull_good (h : Angle.reflectOK g.lon = true) {x : Fractions}
    (hx : Good g x) : Good g (d.pull x) :=
  fun p hp _ hr => hx p hp _ (d.turn_in h hr)

theorem Dir.average (h : Angle.reflectOK g.lon = true) (f : Fractions) :
    expect g (d.pull f) = expect g f := by
  unfold expect
  refine total_eq _ fun p _ => congrArg (· * _) ?_
  unfold pull turn
  split
  · unfold total
    change (g.lon.map (f p ∘ Ray.mir)).sum = _
    rw [← List.map_map (f:=Ray.mir) (g:=f p), ray_reverse h,List.map_reverse,List.sum_reverse]
  rfl

theorem Dir.feature {r : Ray} (hr : r.Valid) (p : Lat) (i : Ix) :
    Harmonic.feature p (d.turn r) i = Harmonic.feature p r (d.pivot i) := by
  simp only [Harmonic.feature,feat,angular,phi,d.X hr,d.Y,pivot,reflect]
  cases hd : d.flip <;> cases i.2.1 <;> simp [sg]

theorem Dir.moment (hg : Checked m g) (h : Angle.reflectOK g.lon = true) (x : Fractions) (i : Ix) :
    Harmonic.moment g (d.pull x) i = Harmonic.moment g x (d.pivot i) := by
  unfold Harmonic.moment
  rw [← d.average h]
  refine expect_congr fun p _ r hr => ?_
  simp only [pull,d.feature (hg.rays _ hr),d.turn_self (hg.rays _ hr)]

theorem Dir.ask (hg : Checked m g) (h : Angle.reflectOK g.lon = true) (x : Fractions)
    (l : Law) (j : Bool) :
    Harmonic.ask g l d.pt j (d.pull x) = payment g (Due j l d) x := by
  unfold Harmonic.ask payment
  rw [← d.average h]
  refine expect_congr fun p _ r hr => ?_
  simp only [pull,Due,d.X (hg.rays _ hr),d.turn_self (hg.rays _ hr)]

theorem Dir.mat (l : Law) (j : Bool) (i k : Ix) :
    l.full j (d.pivot i) (d.pivot k) = l.full j i k := by
  cases hd : d.flip <;> cases j <;> simp [Law.full,coeff,Law.mat,augmented,rho,reserve,pivot,hd]

theorem Dir.sum (f : Vec) : ∑ i, f (d.pivot i) = ∑ i, f i := Equiv.sum_comp d.perm f

theorem Dir.pair (v w : Vec) :
    pairing (fun i => v (d.pivot i)) (fun i => w (d.pivot i)) = pairing v w :=
  d.sum fun i => v i*w i

theorem Dir.joint_eq (l : Law) (j : Bool) (x y : Vec) :
    joint (l.full j) (fun i => x (d.pivot i)) (fun i => y (d.pivot i)) = joint (l.full j) x y := by
  unfold joint
  conv_rhs =>
    rw [← d.sum]
    arg 2
    ext i
    rw [← d.sum]
  simp only [d.mat]

theorem Dir.outside_eq (l : Law) (j : Bool) (x y : Vec) :
    Pair.outside (l.full j) base base (fun i => x (d.pivot i)) (fun i => y (d.pivot i)) =
    Pair.outside (l.full j) base base x y := by
  rw [outside_inside,outside_inside]
  exact congrArg (joint (l.full j) base base - ·) (d.joint_eq l j (base-x) (base-y))

theorem Dir.mark (b : ByteArray) (i : Ix) :
    Harmonic.mark (Shield.prices b d) i = Harmonic.mark (Tiny.readOffer b d.idx) (d.pivot i) := by
  rcases i with ⟨k,(_|_),t⟩ <;> by_cases hd : d.flip = true <;>
    simp [Harmonic.mark,Shield.prices,pivot,Tiny.corner,hd,Shield.opposite]

theorem Dir.bid (b : ByteArray) (l : Law) (δ : ℝ) (i : Ix) (j : Bool) (k : Ix) :
    Harmonic.bid l δ (Harmonic.mark (Shield.prices b d)) i j k =
      Harmonic.bid l δ (Harmonic.mark (Tiny.readOffer b d.idx)) (d.pivot i) j (d.pivot k) := by
  rw [Harmonic.bid,Harmonic.bid,d.mat,d.mark]
  rfl

#print axioms Dir.ask

end N18.Harmonic
