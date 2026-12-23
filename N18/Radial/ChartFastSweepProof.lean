import N18.Radial.ChartFastSweep
import N18.Radial.ChartFastRatesProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


def encodeSweep (F : Series.Formula) (i : Fin 13) (δ : Pair → ℤ) : Sweep :=
  ⟨Word.encode F.inv,memo2 (fun b => encodeTriple (F.select b)),
    memo (fun g => encodeRates (F.rates g i)),δ⟩

@[simp] theorem memo2_eq {A : Type} (f : Bool → A) : memo2 f = f := by
  funext b
  cases b <;> rfl

variable (F : Series.Formula) (i : Fin 13) (δ : Pair → ℤ) (top : Bool)
    (A : Anchor) (W : Sizes) (g : Pair)

def part (a : Bool) :=
  let x := fullSample A W a (Word.encode F.inv)
  let t := encodeTriple (F.select g.1)
  Corners.mk (x.value t A.z) (x.bound t)

theorem bill_eq :
    (Enclosure.bill fun j => (part F A W g j).v.flip g.2) =
      Series.Enclosure.bill (F.value A.see g) := by
  rw [Enclosure.bill_ok]
  congr 1
  funext a
  simp only [part,Word.flip_ok,vertex_value,Word.encode_ok,Series.Formula.value]

theorem demand_eq :
    (Enclosure.demand fun j => (part F A W g j).e.signed g.2).see =
    Series.Enclosure.demand (F.bounded A.see W.see g) := by
  rw [Enclosure.demand_ok]
  congr 1
  funext a
  simp only [part, Enclosure.signed_ok,near_bound,Word.encode_ok,
    Series.Formula.bounded,Series.Anchor.bound]

theorem charge_eq :
    Corners.charge (part F A W g) g.2 top (encodeRates (F.rates g i)) A W (δ g) =
      if top then F.upper A.see W.see g else F.lower A.see W.see g i (δ g) := by
  simp only [Corners.charge,bill_eq,Enclosure.fine_ok,demand_eq,Enclosure.bottom_ok,
    Enclosure.sub_ok,Rates.bound_ok,rates_ok,Word.a_ok,Rates.val_ok,
    Series.Formula.upper,Series.Formula.lower]

theorem run_sweep :
    (encodeSweep F i δ).run top A W A.attitude (A.reach W) g =
      if top then F.upper A.see W.see g else F.lower A.see W.see g i (δ g) := by
  simp only [encodeSweep,Sweep.run,memo2_eq,memo_eq]
  exact charge_eq F i δ top A W g

theorem line_eq (L : Line) (y : Word) :
    (encodeSweep F i δ).line top L W y g =
      if top then F.upper (L.anchor y).see W.see g
      else F.lower (L.anchor y).see W.see g i (δ g) := by
  simp only [Sweep.line,memo2_eq]
  exact run_sweep F i δ top (L.anchor y) W g

end N18.Radial.Fast
