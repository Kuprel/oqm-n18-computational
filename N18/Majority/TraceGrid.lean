import N18.Majority.Rows

/-! # Extending the stored half of the transfer table by reflection -/
noncomputable section
namespace N18.Majority
open Wheel
open Harmonic (Ray Tilt H)

@[simp] theorem Trace.twice (u : Trace) : u.mirror.mirror = u := rfl

structure TraceGrid (m : ℕ) where
  v : Vertex
  z : Triple
  e : ℕ
  t : Tilt
  rs : List Ray

namespace TraceGrid
variable {m : ℕ} (l : TraceGrid m)

def r : CircleIx m := l.z.roll
def low (i : CircleIx m) := reply (light l.v.law l.t l.z.low) (raw l.rs i)
def high (i : CircleIx m) := reply (light l.v.law l.t l.z.high) (raw l.rs i)
def direct (i : CircleIx m) := moveAt l.v.law (l.v.tops l.z) l.e
  (l.low (i-l.r)) (l.low (i+l.r)) (l.high i)

def book := GridTrace l.v.law (l.v.tops l.z) l.e l.z l.t (nodes l.rs)
def entry (i : CircleIx m) := atIndex l.book i.val

structure Valid (l : TraceGrid m) : Prop where
  size : l.rs.length = 2*m
  roll : l.z.roll ≤ 4*m

variable {l : TraceGrid m} (q : l.Valid)
include q in
theorem Valid.length : l.book.size = 2*m := by simp [book,GridTrace,q.size]
variable [NeZero m]

@[simp] theorem low_mirror (i : CircleIx m) : l.low (refl i) = l.low i := by
  simp only [low,raw,folded_refl]

@[simp] theorem high_mirror (i : CircleIx m) : l.high (refl i) = l.high i := by
  simp only [high,raw,folded_refl]

private theorem mapped_range {α : Type} (f : ℕ → α) {k n : ℕ} (h : k < n) (d : α) :
    ((Array.range n).map f).getD k d = f k := by
  rw [read_array _ (by simpa using h),Array.getElem_map,Array.getElem_range]

include q

theorem Valid.half_entry (i : CircleIx m) (h : i.val < 2*m) : l.entry i = l.direct i := by
  have k : i.val < l.book.size := by rwa [q.length]
  rw [entry,atIndex,if_pos k]
  unfold book GridTrace
  dsimp only
  rw [mapped_range _ (by rwa [count_nodes,q.size] : i.val < (nodes l.rs).size)]
  have low' (u : CircleIx m) :
      ((nodes l.rs).map fun p => answer (light l.v.law l.t l.z.low) p.pt).getD
        (folded u) default = l.low u := read_answer q.size _ u
  have high' : answer (light l.v.law l.t l.z.high) ((nodes l.rs).getD i.val default).pt = l.high i := by
    have hd : folded i = i.val := if_pos h
    rw [← hd,read_ray q.size,same_reply]
    rfl
  have ha := low' (i-l.r)
  have hb := low' (i+l.r)
  rw [folded,r,val_back i q.roll] at ha
  rw [folded,r,val_forward] at hb
  rw [count_nodes,q.size,ha,hb,high']
  rfl

theorem Valid.reflect_half (i : CircleIx m) (h : i.val < 2*m) :
    l.entry (refl i) = (l.entry i).mirror := by
  simp only [entry,atIndex,q.length,val_refl,if_pos h]
  rw [if_neg (by omega),show 2*(2*m)-1-(4*m-1-i.val) = i.val by omega]

theorem Valid.reflect (i : CircleIx m) : l.entry (refl i) = (l.entry i).mirror := by
  rcases left_or_right i with h|h
  · exact q.reflect_half i h
  · have e := q.reflect_half (refl i) h
    rw [refl_refl] at e
    rw [e,Trace.twice]

theorem Valid.value (i : CircleIx m) :
    l.entry i = l.direct i ∨ l.entry i = (l.direct (refl i)).mirror := by
  rcases left_or_right i with h|h
  · exact .inl (q.half_entry i h)
  · right
    rw [← q.half_entry _ h,q.reflect,Trace.twice]

theorem Valid.fit (i : CircleIx m) :
    FitsTrace (l.low (i-l.r)) (l.low (i+l.r)) (l.high i) (l.entry i) := by
  rcases q.value i with h|h
  · rw [h]
    exact move_ok ..
  · rw [h,direct,← refl_add,← refl_sub,low_mirror,low_mirror,high_mirror]
    exact (move_ok ..).reflect

theorem Valid.safe {g : Spec} {d : Harmonic.Dir} {x y z : Source} (he : l.e = marginTicks g)
    (i : CircleIx m) (hx : SafeReply g d (l.low (i-l.r)) x)
    (hy : SafeReply g d (l.low (i+l.r)) y) (hz : SafeReply g d (l.high i) z) :
    FitsSources x y z (l.entry i) := by
  rcases q.value i with h|h
  · rw [h,direct,he]
    exact safe_move hx hy hz _ _
  · rw [h,direct,he,← refl_add,← refl_sub,low_mirror,low_mirror,high_mirror]
    exact (safe_move hy hx hz _ _).reflect

#print axioms Valid.fit
#print axioms Valid.safe
end TraceGrid
end N18.Majority
