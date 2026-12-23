import N18.Radial.ChartTinyNativeQuick

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


def rescale (w : Vector) (d : Table → ℝ) (x : Table) := d x / bill mark (Pole.flat w) x

def exchange (w : Vector) (E : Block) : Block :=
  let v := max (1/1000000000000) (value E.peak w)
  ⟨{ E.e with low := down (E.e.low/v), high := down (E.e.high/v) },E.peak⟩

def changeScale (w : Vector) (vs : List Batch) : List Batch :=
  vs.map fun b => (b.1,b.2.map (exchange w))

theorem down_le (a : ℚ) : down a ≤ a := by
  rw [down,div_le_iff₀ (by norm_num)]
  exact Int.floor_le _

theorem down_mono {a b : ℚ} (h : a ≤ b) : down a ≤ down b := by
  unfold down
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (Int.floor_mono (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 1000000000000)))

theorem bill_pos {w : Vector} (hw : ∀ i, 0 < Pole.flat w i) (s b : Bool)
    {R : Frame} (hR : Interior R) : 0 < bill mark (Pole.flat w) (tag s b R) := by
  have hx := Cap.mark_one s b hR
  have hm : ∃ i, 0 < mark i (tag s b R) := by
    by_contra! he
    have ha := Finset.sum_nonpos (s := Finset.univ) (fun i _ => he i)
    linarith only [hx,ha]
  obtain ⟨i,h⟩ := hm
  exact (mul_pos h (hw i)).trans_le (Finset.single_le_sum
    (fun j _ => mul_nonneg (mark_nn j _) (hw j).le) (Finset.mem_univ i))

variable {S : Strip} {d : Table → ℝ} {E : Block} {w : Vector}

theorem Block.Good.exchange (g : E.Good S d) (hw : ∀ i, 0 < Pole.flat w i)
    (hd : ∀ {R : Frame}, Interior R → ∀ s b, 0 ≤ d (tag s b R)) :
    (Wing.exchange w E).Good S (rescale w d) := by
  let v := max (1/1000000000000) (value E.peak w)
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨g.width,g.cap,down_mono (div_le_div_of_nonneg_right g.high hv.le),
    g.prune,?_,g.major⟩
  intro R hR t ht he
  let x := tag E.e.s E.e.b R
  change S.y R = line E.e.l E.e.u t at he
  have hp := (g.price R hR t ht he : line E.e.low E.e.high t ≤ d x)
  have hx : x ∈ Cap.region S E.e := by
    have f : (E.e.l:ℝ) < E.e.u := by exact_mod_cast g.width
    refine ⟨R,rfl,hR,?_⟩
    rw [he]
    unfold line
    constructor <;> nlinarith only [ht.1,ht.2,f]
  have hb : 0 < bill mark (Pole.flat w) x := bill_pos hw _ _ hR
  have he' : bill mark (Pole.flat w) x ≤ (v:ℝ) :=
    (g.prune w x hx).trans (by exact_mod_cast (le_max_right (1/1000000000000:ℚ) (value E.peak w)))
  change line (down (E.e.low/v)) (down (E.e.high/v)) t ≤ d x / bill mark (Pole.flat w) x
  refine (line_le ⟨ht.1.le,ht.2.le⟩ (Rat.cast_le.mpr (down_le (E.e.low/v)))
    (Rat.cast_le.mpr (down_le (E.e.high/v)))).trans ?_
  rw [Rat.cast_div,Rat.cast_div,show line ((E.e.low:ℝ)/v) ((E.e.high:ℝ)/v) t =
    line E.e.low E.e.high t / v by unfold line; ring]
  exact (div_le_div_of_nonneg_right hp (hb.le.trans he')).trans
    (div_le_div_of_nonneg_left (hd hR _ _) hb he')

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
