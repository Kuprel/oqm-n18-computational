import N18.Radial.ChartFastFieldProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


open Fixed.Series (Stride Formula)

def formulas (F : Formula) (δ : Pair → ℤ) :=
  let v := save2 fun b => encodeTriple (F.select b)
  let h := save4 δ
  cache fun i : Fin 13 =>
    Sweep.mk (Word.encode F.inv) v.get (at4 (save4 fun g => encodeRates (F.rates g i))) (at4 h)

theorem formulas_ok (F : Formula) (δ : Pair → ℤ) (i : Fin 13) :
    (formulas F δ).get i = encodeSweep F i δ := by
  simp only [formulas,cache_ok,encodeSweep,save2_ok,save4_ok,memo2_eq,memo_eq]

variable (L : Lattice.Layout) (F : Formula) (S : Stride) (c t : ℕ) (top : Bool)

def data : Input :=
  ⟨formulas F Balance.floorWord,cache (fun i => encodeSizes (S.sizes L i))⟩

def field :=
  costs (board L) (data L F S) (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio t)) top

def net :=
  if top then F.over S L (Batch.point c t) (false,false)
  else F.under S L (Batch.point c t) Balance.floorWord (false,false)

def rowAt (i : Fin 13) (j : Fin (numRows L i)) :=
  (((board L).table.get i).get j).line (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio t))

theorem at_vertex (i : Fin 13) (j : Fin (numRows L i)) (k : Fin (numCols L)) (g : Pair) :
    ((rowAt L c t i j).anchor ((board L).x.get k)).see =
    Fixed.Series.node L (Batch.point c t) (false,false) (point L i j k g) := by
  simp only [rowAt,board_lat,board_x,Slice.line,assemble,latitude,
    Anchor.see,Line.anchor,Word.encode_ok]
  rfl

theorem represents : Represents L (field L F S c t top) (net L F S c t top) := by
  intro i j k g
  simp only [field,costs,keep_ok,cache_ok,data,formulas_ok,actual_eq,line_eq,sizes_ok]
  have e := at_vertex L c t i j k g
  unfold rowAt at e
  rw [e]
  cases top <;> rfl

theorem counts (Q : Batch.Quote) :
    ((fromQuote Q).tally (encodeSheet Q.prices) (board L) (field L F S c t top)).see =
      Q.count L (net L F S c t top) :=
  tally_ok L Q _ _ (represents L F S c t top)

end N18.Radial.Fast
