import N18.Radial.ChartMidBlaze
import N18.Radial.ChartMidSparse

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Blaze
open Limb (Terms4 Holds Stores compress store zero_stores)

theorem term_ok {s x t : Int64} {a b c : ℤ}
    (hs : Stores s a) (hx : Stores x b) (ht : Stores t c) :
    Stores (term s x t) (product a b + c) := by
  unfold term
  split
  · next h =>
    rw [beq_iff_eq] at h
    subst s
    have e : (0:ℤ) = a := hs (by decide)
    rw [← e,Trailing.zero,zero_add]
    exact ht
  · rw [Swift.plus_ok,Swift.times_ok]
    exact (hs.times hx).plus ht

def meld (s t : Track) : Track :=
  ⟨s.pole + t.pole,s.tangent + t.tangent,s.ring + t.ring,s.tilt + t.tilt⟩

theorem add_step (q s t : Track) (a : ℤ) :
    meld s (combine q t a) = meld (combine q s a) t := by
  simp [meld,combine,add_left_comm,add_comm]

set_option maxHeartbeats 48000 in
theorem trace_ok {x u v : Int64} {y a b : ℤ}
    (h : Stores x y) (l : List Track) (e : Stores u a) (f : Stores v b)
    {r : Terms4} {s : Track} (m : Holds r s) :
    Holds (trace x (l.map compress) u v r.a r.b r.c r.d) (meld s (accumulate y l a b)) := by
  induction l generalizing u v a b r s with
  | nil =>
    simp only [List.map_nil,trace,accumulate,meld,add_zero]
    exact m
  | cons q l ih =>
    rw [List.map_cons,trace,accumulate,two_mul,add_step]
    have t := h.times f
    let p := compress q
    let d := Terms4.mk (term p.a u r.a) (term p.b u r.b) (term p.c u r.c) (term p.d u r.d)
    have md : Holds d (combine q s a) :=
      ⟨term_ok (store _) e m.1,term_ok (store _) e m.2.1,
        term_ok (store _) e m.2.2.1,term_ok (store _) e m.2.2.2⟩
    simp only [Swift.minus_ok,Swift.plus_ok,Swift.times_ok]
    have hi := ih f ((t.plus t).minus e) md
    simpa only [p,d] using hi

open Trailing (prepare clean clean_ok)

theorem feed_eq (a : Axis) (x : ℤ) :
    feed (prepare a) x = sample a.data x := by
  have h := trace_ok (store (clamp x)) (clean a.data)
    (show Stores 144115188075855872 unit from fun _ => rfl) (store (clamp x))
    (show Holds ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ from ⟨zero_stores,zero_stores,zero_stores,zero_stores⟩)
  simp only [clean_ok,meld,zero_add] at h
  exact h.correct

theorem probe_eq (a b : Axis) (x y : Circle) :
    probe (prepare a) (prepare b) x y = atAngles a b x y := by
  simp only [probe,point,feed_eq]
  rfl

theorem sampleGrid_eq {n : ℕ} (a b : Axis) (x y : Knots n Circle) :
    sampleGrid (prepare a) (prepare b) x y = tabulate a b x y := by
  simp only [sampleGrid,probe_eq,tabulate]

theorem tables_eq {n : ℕ} (a b : Axis) (x y : Knots n Circle)
    (w : Cache n ℤ) (roles : Four Role) :
    tables (prepare a) (prepare b) x y w roles =
      Direct.tables (Limb.prepare a) (Limb.prepare b) x y w roles := by
  simp only [tables,Direct.tables,Swift.sample_eq,sampleGrid_eq,Limb.sampleGrid_eq]

end Blaze

end N18.Radial.MidCalc
