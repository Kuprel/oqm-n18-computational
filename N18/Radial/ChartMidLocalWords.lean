import N18.Radial.ChartMidEdges
import N18.Radial.ChartMidCellGram

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

def matrixReal (M : Matrix9) : Rect 9 9 := fun i j => real (get9 M i j)
def Rule.run {n : ℕ} (J : Rule n) (w : Site) (E : Edges) (L : Strip) (k : Choice) :=
  (L.role k).compute (Fast.cache J.masses) (J.table w E)

variable {w : Site} {n : ℕ} {J : Rule n} {P : Pane} {E : Edges}
    (hw : w.Valid) (ht : w.Tables) (h : E.Matches P 13) (p : P.Good)
    (v : J.Valid) (hn : n ≤ 7)

include hw ht h p v hn in
theorem Rule.run_near (L : Strip) (k : Choice) (i j : Fin 9) :
    Near (get9 (J.run w E L k) i j) (L.gridGram k w P J i j) 15100000 := by
  rw [run,get9_compute]
  refine tensor_near v hn (L.integrand_bound k hw i j) ?_
  intro a s b t
  obtain ⟨hc,hs,_⟩ := Edges.compass h p v a s
  have hy := (Edges.compass h p v b t).2.2
  have hu : |real (J.compass E.c E.d b t).cos| ≤ 1 := clamp_ok _
  have u := L.point k hw ht hs hc hy hu
  rw [table,tabulate_eq]
  exact u.gram hw hc i j

def baseError : ℝ := 27/100000000000

include hw ht h p hn in
theorem Rule.local_ok (hr : J.Ready P.u P.v) (L : Strip) (k : Choice) :
    Moment.Local (uniform.restrict P.region) (L.observe k w)
      (matrixReal (J.run w E L k)) unity P.area baseError := by
  refine L.verify k hw p hr p.area (by norm_num [baseError]) (fun i j => ?_)
  rw [← mul_sub,abs_mul,abs_of_pos p.area,abs_sub_comm,← mul_add]
  apply mul_le_mul_of_nonneg_left _ p.area.le
  have e := Rule.run_near hw ht h p hr.1 hn L k i j
  exact (add_le_add e le_rfl).trans (by norm_num [baseError,tick,unit])

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
