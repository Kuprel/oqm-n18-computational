import N18.Radial.ChartTinyUpright

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


def center (v p : Vector) :=
  ((List.finRange 22).map fun k => if 0 < v k then p k else 2).foldr min 2

def value (v p : Vector) :=
  let c := center v p
  c + Pole.dot v (fun i => max 0 (p i - c))

theorem value_ok (s b : Bool) {l u : ℚ} {R : Frame} (hR : Interior R)
    (hz : Hats.height R ∈ Icc (l:ℝ) u) (p : Vector) :
    bill mark (Pole.flat p) (tag s b R) ≤ (value (Cap.crest s b l u) p:ℝ) := by
  let c := center (Cap.crest s b l u) p
  let q := fun i => max 0 (p i-c)
  have hp (i : Axis) : 0 ≤ Pole.flat q i := by
    rw [Pole.flat]
    exact_mod_cast le_max_left (0:ℚ) _
  have h := Cap.crest_cost s b hz hp (α := 1) (by norm_num)
  simp only [Rat.cast_one,one_mul] at h
  change _ ≤ ((c + Pole.dot (Cap.crest s b l u) q:ℚ):ℝ)
  rw [Rat.cast_add]
  refine le_trans ?_ (add_le_add le_rfl h)
  have g : (c:ℝ) = ∑ i, mark i (tag s b R)*(c:ℝ) := by
    rw [← Finset.sum_mul,Cap.mark_one s b hR,one_mul]
  rw [g,bill,bill,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mark_nn _ _)
  simp only [Pole.flat,q,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
  linarith only [le_max_right (0:ℝ) ((p i.1:ℝ)-c)]

structure Block where
  e : Edge
  peak : Vector

namespace Block
variable (E : Block)

def drop (p : Vector) := decide (value E.peak p < E.e.low)

structure Good (S : Strip) (d : Table → ℝ) : Prop where
  width : E.e.l < E.e.u
  cap : ∀ i, 0 ≤ E.e.cap i
  high : E.e.low ≤ E.e.high
  prune : ∀ p : Vector, ∀ x ∈ Cap.region S E.e, bill mark (Pole.flat p) x ≤ (value E.peak p:ℝ)
  price : ∀ R, Interior R → ∀ t ∈ Ioo (0:ℝ) 1, S.y R = line E.e.l E.e.u t →
    line E.e.low E.e.high t ≤ d (tag E.e.s E.e.b R)
  major : ∀ (i : Axis) (F : Table → ℝ) {P Q : ℝ}, 0 ≤ Q →
    (∀ R, Interior R → S.y R ∈ Ioo (E.e.l:ℝ) E.e.u →
      F (tag E.e.s E.e.b R) ≤ Cap.mid i (tag E.e.s E.e.b R) * max 0 (P-Q*(S.y R-E.e.l))) →
    Major (Cap.region S E.e) F
      (mean i.2*((E.e.cap i.1:ℝ)*gain P Q (E.e.u-E.e.l))/2)

namespace Good
variable {S : Strip} {d : Table → ℝ} {E : Block} (g : E.Good S d)
include g

theorem bound (i : Axis) :
    Major (Cap.region S E.e) (Cap.mid i) (mean i.2*(E.e.mass i.1:ℝ)) := by
  have a := g.major i (Cap.mid i) (P := 1) (Q := 0) le_rfl (by simp)
  refine a.widen (le_of_eq ?_)
  simp [Edge.mass,Edge.width,gain]
  ring

theorem kept (p : Vector) {x : Table} (hx : x ∈ Cap.region S E.e)
    (hd : d x ≤ bill mark (Pole.flat p) x) : (!E.drop p) = true := by
  have f := (hd.trans (g.prune p _ hx))
  obtain ⟨R,rfl,hR,hy⟩ := hx
  obtain ⟨t,ht,e⟩ := interpolate hy
  have a : (E.e.low:ℝ) ≤ line E.e.low E.e.high t := by
    have hl : (E.e.low:ℝ) ≤ E.e.high := by exact_mod_cast g.high
    unfold line
    linarith only [mul_le_mul_of_nonneg_left hl ht.1.le]
  have v := (a.trans (g.price R hR t ht e)).trans f
  have h : E.e.low ≤ value E.peak p := by exact_mod_cast v
  simp [drop,not_lt.mpr h]

end Good
end Block

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
