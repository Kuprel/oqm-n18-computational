import N18.Radial.ChartFastCatalog

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


open N18.Interpolation.LabelLaw.Ball

variable (G : Batch.Engine) (B : Series.Block)

def families :=
  let p := if B.polar then Records.polar else Records.low
  save2 fun s => librarySet G.d (Box.Three.ofData p s) (Box.Three.ofData G.q s)

theorem families_ok :
    families G B = save2 (fun s => encodeTriple ((G.formula B).select s)) := by
  unfold families
  apply congrArg save2
  funext s
  rw [librarySet_ok]
  cases s <;> rfl

def gathered : Cache 13 Sweep :=
  let v := families G B
  let h := save4 Balance.floorWord
  let D := Fixed.Series.coefficient G.d⁻¹
  cache fun i =>
    Sweep.mk (Word.encode D) v.get
      (at4 (save4 fun g => encodeRates
        (Fixed.Series.makeRates Bank.baseWords G.E D g.1 g.2 i))) (at4 h)

theorem gathered_ok : gathered G B = formulas (G.formula B) Balance.floorWord := by
  rw [gathered,families_ok,formulas]
  rfl

end N18.Radial.Fast
