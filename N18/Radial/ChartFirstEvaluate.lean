import N18.Radial.ChartFirstLookup

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Fast Fast.Refine


variable (cost : ChargeAt) (L : Lattice.Layout) (F : Fixed.Series.Formula)
    (S : Fixed.Series.Stride) (c t : ℕ)

def evaluate : Base.Data L :=
  let A := Fast.data L F S
  signedData cost (Fast.board L) A (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio t))
    (Edges.load (A.sweeps.get 0).source)

def atAnchor (p : L.Sites) : Anchor :=
  ((rowAt L c t p.2.1.1 p.2.1.2).anchor ((Fast.board L).x.get p.2.2))

theorem evaluate_ok (p : L.Sites) (a : Bool) :
    Base.read L (evaluate cost L F S c t) p a =
      let A := atAnchor L c t p
      let W := encodeSizes (S.sizes L p.2.1.1)
      cost A W p.1 a (part F A W p.1 a) := by
  simp only [Base.read,Base.entry,evaluate,signedData,keep_ok,cache_ok,Fast.data,formulas_ok]
  erw [cache_ok,cache_ok]
  exact from_row F p.2.1.1 Balance.floorWord cost (rowAt L c t p.2.1.1 p.2.1.2)
    (encodeSizes (S.sizes L p.2.1.1)) ((Fast.board L).x.get p.2.2) p.1 a

theorem evaluate_noLoss (polar : Bool) :
    Base.read L (evaluate noLoss L F S c t) = atSite F S L (point polar c t) := by
  funext p a
  rw [evaluate_ok]
  simp only [noLoss,part,Enclosure.fine_ok,Enclosure.signed_ok,near_bound,Word.a_ok,
    Word.flip_ok,vertex_value,Word.encode_ok,sizes_ok]
  have hp : (atAnchor L c t p).see =
      Fixed.Series.node L (point polar c t) (false,false) p :=
    Fast.at_vertex L c t p.2.1.1 p.2.1.2 p.2.2 p.1
  rw [hp]
  simp only [atSite,lowerWord,sub_zero,Fixed.Series.Formula.value,Fixed.Series.Formula.bounded,
    Fixed.Series.Anchor.bound]

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
