import N18.Harmonic.Parameters

/-!
# Normalization of each rounded grid
-/
noncomputable section
namespace N18.Harmonic
open Tiny Angle

theorem massAt_cast (k : K) (p : Lat) :
    (massAtKnot k p:ℝ) = ((L:ℝ) * (2*U)) * (p.hat k * p.weight) := by
  simp only [massAtKnot,Int.cast_mul,span_scale,Int.cast_natCast,Int.cast_add,apply_ite Int.cast,
    Int.cast_zero,Lat.hat,Lat.weight,Lat.l,Lat.r,u_val]
  split_ifs <;> ring

theorem masses_sum {xs : List Lat} (hm : masses xs = true) (k : K) :
    total xs (fun p => p.hat k * p.weight) = (widths.get k:ℝ)/2000 := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp hm k (List.mem_finRange _))
  change isum xs (massAtKnot k) = _ at h
  have hc := congrArg (fun x : ℤ => (x:ℝ)) h
  simp only [isum_cast,massAt_cast,total_mul_left,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat,u_val,L] at hc
  norm_num at hc ⊢
  linarith only [hc]

variable {q : List Ray}

theorem angular_mean (h : ∀ f : Test, onGrid q (fun x y => f (-x) y) = onGrid q f)
    (hy : total q Ray.Y = 0) (i : SignPair) :
    total q (fun r => angular r i) = q.length/4 := by
  have hp (x y : ℝ) :
      phi (-x) y i + phi x y i = 1/2 + (sg i.2/2)*y := by unfold phi; ring
  have e : onGrid q (fun x y => phi (-x) y i) + onGrid q (fun x y => phi x y i) =
      (q.length:ℝ)*(1/2) := by
    simp only [onGrid,← total_add,hp]
    rw [total_add,total_const,total_mul_left,hy,mul_zero,add_zero]
  rw [h (fun x y => phi x y i)] at e
  unfold onGrid at e
  unfold angular
  linarith only [e]

def angleCheck (m : Bool) (q : List Ray) :=
  if m then twoCheck (q.length/2) q else oneCheck (q.length/2) q

structure Checked (m : Bool) (g : Grid) : Prop where
  lat : latitudes g.lat = true
  atoms : ∀ p ∈ g.lat, p.check = true
  size : 0 < g.lon.length ∧ g.lon.length < 2^64
  rays : ∀ r ∈ g.lon, r.Valid
  mirror : ∀ f : Test, onGrid g.lon (fun x y => f (-x) y) = onGrid g.lon f
  rule : Rule g.lon (dil m) m
  weights : mean g = base
  dirs : ∀ d ∈ extended g.tilt, d.check = true
  track : walk Dir.next (extended g.tilt) = true

theorem angleCheck_sound {m : Bool} (h : angleCheck m q = true) :
    (∀ r ∈ q, r.Valid) ∧ (∀ f : Test, onGrid q (fun x y => f (-x) y) = onGrid q f) ∧
    Rule q (dil m) m := by
  cases m
  · have e : dil false = 1 := by norm_num [dil,dilNum]
    rw [e]
    exact one_sound h
  · obtain ⟨hc,hr⟩ := two_sound h
    have e : dil true = dilation := by norm_num [dil,dilNum,dilation]
    rw [e]
    exact ⟨hc.valid,hc.mirror,hr⟩

variable {g : Grid} {m : Bool}

theorem layout_sound (hl : layout g = true) (ha : angleCheck m g.lon = true) :
    Checked m g := by
  simp only [layout,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨hz,hm⟩,hn⟩,hy⟩,hd⟩,ht⟩ := hl
  obtain ⟨hv,hr,hc⟩ := angleCheck_sound ha
  refine ⟨hz,List.all_eq_true.mp (Bool.and_eq_true _ _|>.mp hz).1,hn,hv,hr,hc,?_,
    List.all_eq_true.mp hd,ht⟩
  change isum g.lon Y = 0 at hy
  have he := congrArg (fun x : ℤ => (x:ℝ)) hy
  simp only [isum_cast,Y_real,total_mul_left,Int.cast_zero] at he
  have h0 := (mul_eq_zero.mp he).resolve_left u_pos.ne'
  have h1 : 0 < (g.lon.length:ℝ) := by exact_mod_cast hn.1
  funext i
  unfold mean expect feature feat
  calc
    _ = total g.lat (fun p => (1/4)*(p.hat i.1 * p.weight)) := by
      apply total_eq
      intro p _
      rw [total_mul,angular_mean hr h0]
      field_simp
    _ = base i := by rw [total_mul_left,masses_sum hm]; unfold base width;ring

theorem Checked.safe (h : Checked m g) {l : Law} (hl : Law.check m l = true)
    {d : Dir} (hd : d ∈ extended g.tilt) : Safe g l d.pt :=
  ⟨h.size,h.rays,fun _ hp => safe_beam hl (h.atoms _ hp) (h.dirs _ hd)⟩

#print axioms layout_sound
end N18.Harmonic
