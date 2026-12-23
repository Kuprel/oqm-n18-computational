import N18.Radial.ChartTwinSteer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Bank Chart.Lattice
open N18.Interpolation.LabelLaw.Ball.Offers (Patch lowPairs)


def packedLine (ws : List Link) (i j : Fin 22) :=
  line (catalogue i).m (catalogue j).m (collect i ws) (collect j ws)

def packedContext (p q : Ball.Data) (d : ℚ) (L R : List Link) (i : Fin 22) : Context :=
  let t := catalogue i
  ⟨p,q,t.straight,t.positive,d,t.m,(catalogue (i+1)).m,packedLine L i (i+1),
    packedLine R i (i+1),margin t.straight t.positive⟩

theorem packedContext_ok (p q : Ball.Data) (d : ℚ) (ps : List Patch) (s b : Bool) (u : Fin 13) :
    packedContext p q d (lowPairs.map (link true)) (ps.map (link false)) (startId s b u) =
      context p q d ps s b (startId s b u) := by
  have e := (pair_info s b u).1
  rw [Prod.mk.injEq] at e
  simp only [packedContext,context,packedLine,segment,collect_eq,e.1,e.2]

def wanted (i : Fin 22) : Bool :=
  i.val != 8 && i.val != 15 && i.val != 18 && i.val != 21

theorem wanted_start : ∀ s b i, wanted (startId s b i) = true := by decide +kernel

def inspectAll (p q : Ball.Data) (d : ℚ) (ps : List Patch) (test : Context → Bool) :=
  let L := lowPairs.map (link true)
  let R := ps.map (link false)
  (List.finRange 22).all fun i =>
    !wanted i || test (packedContext p q d L R i)

theorem test_of_all {p q : Ball.Data} {d : ℚ} {ps : List Patch} {test : Context → Bool}
    (h : inspectAll p q d ps test = true) (s b : Bool) (i : Fin 13) :
    test (context p q d ps s b (startId s b i)) = true := by
  have a := List.all_eq_true.mp h (startId s b i) (by simp)
  simpa only [wanted_start,Bool.not_true,Bool.false_or,packedContext_ok] using a

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
