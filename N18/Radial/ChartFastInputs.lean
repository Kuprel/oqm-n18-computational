import N18.Radial.ChartFastLatitudes

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


open Fixed (Interval count)

def atRates (v : Cache 22 Interval) (D E : Bank.Inputs) (d : Interval)
    (g : Pair) (i : Fin 13) : Fixed.Series.Rates :=
  let k := knot v i g
  let e := k.i
  let f := k.j
  let m (a : Fin 22) := ((count E a).sub (count D a)).mul d
  ⟨count D e,m e,(count D f).sub (count D e),(m f).sub (m e),k.d.inv,k.x⟩

theorem atRates_ok (D E : Bank.Inputs) (d : Interval) (g : Pair) (i : Fin 13) :
    atRates (cache Fixed.Circle.level) D E d g i = Fixed.Series.makeRates D E d g.1 g.2 i := by
  simp only [atRates,knot,cache_ok]
  rfl

variable (G : Batch.Engine) (B : Series.Block)

def quick :=
  let v := families G B
  let h := save4 Balance.floorWord
  let D := Fixed.Series.coefficient G.d⁻¹
  let V := cache Fixed.Circle.level
  cache fun i : Fin 13 =>
    Sweep.mk (Word.encode D) v.get
      (at4 (save4 fun g => encodeRates (atRates V Bank.baseWords G.E D g i))) (at4 h)

theorem quick_ok : quick G B = gathered G B := by
  simp only [quick,gathered,atRates_ok]

def fixedInput (s : ℕ) :=
  let S := Fixed.Series.stride B
  let L := Lattice.design s
  Input.mk (quick G B) (cache (fun i => encodeSizes (S.sizes L i)))

theorem input_ok (s : ℕ) : fixedInput G B s = entry s G B := by
  rw [fixedInput,entry,quick_ok]

end N18.Radial.Fast
