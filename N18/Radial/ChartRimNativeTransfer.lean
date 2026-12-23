import N18.Radial.ChartRimNativeSafety

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Cap Pole

namespace FastCheck
open Pole.Native

def guide (G : Guide) : TinyNative.Rim.Guide := ⟨G.low,G.high,G.discount⟩

def piece (J : Cell) : TinyNative.Rim.Slice := ⟨J.l,J.u⟩

def arc (Γ : Grid) (B : Ring) : TinyNative.Rim.Arc :=
  ⟨kind B.C,B.b,B.pos,(Γ B).map piece⟩

theorem slope_eq (S : Slopes) (C : Circle) (X Z U E : Fast.Word) :
    (TinyNative.Rim.slope (encodeSlopes S) (kind C) X Z U E).interval =
      S.read C X.interval Z.interval U.interval E.interval := by
  cases C <;>
    simp [encodeSlopes,TinyNative.Rim.slope,Slopes.read,kind,
      TinyNative.Kind.straight,Circle.straight]

theorem corner_eq (m : ℤ) (P Q : Fast.Word) :
    (TinyNative.Rim.corner m P Q).interval =
      Fixed.Series.corner Fixed.Interval.one m Fixed.Interval.zero P.interval Q.interval := by
  simp [TinyNative.Rim.corner,Fixed.Series.corner]
  rfl

theorem mix_eq (P Q : Slopes) (C : Circle) (X Z U E M : Fast.Word) :
    (TinyNative.Rim.mix (encodeSlopes P) (encodeSlopes Q) (kind C) X Z U E M).interval =
      Slopes.merged P Q C X.interval Z.interval U.interval E.interval M.interval := by
  simp [TinyNative.Rim.mix,Slopes.merged,Fixed.Series.span,corner_eq,slope_eq]

theorem bound_eq (l u : ℚ) :
    (TinyNative.Rim.envelope l u).interval = envelope l u := by
  simp [TinyNative.Rim.envelope,envelope,coefficient_eq]

theorem turn_eq (Γ : Grid) (B : Ring) :
    TinyNative.Rim.turn (arc Γ B) = Cell.flag B := by
  rcases B with ⟨C,b,q⟩
  cases C <;> rfl

variable (Γ : Grid) (B : Ring) (J : Cell)

theorem base_eq : (piece J).base (arc Γ B) = J.base B := by
  simp only [TinyNative.Rim.Slice.base,piece,arc,Cell.base,root_eq]
  rfl

theorem top_eq : (piece J).top (arc Γ B) = J.top B := by
  simp only [TinyNative.Rim.Slice.top,piece,arc,Cell.top,root_eq]
  rfl

theorem low_eq : (piece J).low (arc Γ B) = J.low B := by
  rw [TinyNative.Rim.Slice.low,base_eq]
  rfl

theorem high_eq : (piece J).high (arc Γ B) = J.high B := by
  rw [TinyNative.Rim.Slice.high,top_eq]
  rfl

theorem start_eq : (piece J).start (arc Γ B) = J.start B := by
  rw [TinyNative.Rim.Slice.start,base_eq]
  rfl

theorem finish_eq : (piece J).finish (arc Γ B) = J.finish B := by
  rw [TinyNative.Rim.Slice.finish,top_eq]
  rfl

theorem range_eq : ((piece J).range (arc Γ B)).interval = J.axialRange B := by
  rw [TinyNative.Rim.Slice.range,base_eq,turn_eq,Pole.Native.bitSign_eq,Cell.axialRange]
  split <;> exact bound_eq _ _

theorem amount_eq (G : Guide) (P Q : Slopes) :
    (piece J).amount (arc Γ B) (guide G) (encodeSlopes P) (encodeSlopes Q) =
      J.amount B G P Q := by
  simp only [TinyNative.Rim.Slice.amount,start_eq,finish_eq,low_eq,high_eq,turn_eq,
    show (arc Γ B).k = kind B.C by rfl,Fast.Word.a_ok,mix_eq,bound_eq,range_eq,
    Pole.Native.bitSign_eq,coefficient_eq]
  rfl

theorem scale_eq (u : ℚ) : TinyNative.Rim.scale u = scale u := rfl

theorem favorable_eq : (piece J).favorable (arc Γ B) ↔ J.favorable B := by
  rw [TinyNative.Rim.Slice.favorable,turn_eq,base_eq,
    show (arc Γ B).k = kind B.C by rfl,root_eq]
  rfl

theorem floorRate_eq (G : Guide) (a : ℚ) :
    (piece J).floorRate (arc Γ B) (guide G) a = J.floorRate B G a := by
  rw [TinyNative.Rim.Slice.floorRate,
    show (arc Γ B).k = kind B.C by rfl,straight_eq,Cell.floorRate]
  simp only [favorable_eq]
  rfl

theorem item_eq (G : Guide) (P Q : Slopes) :
    (piece J).item (arc Γ B) Pole.Native.table (guide G) (encodeSlopes P) (encodeSlopes Q) =
      tile (J.edge B G P Q) := by
  rw [TinyNative.Rim.Slice.item,floorRate_eq,amount_eq,high_eq,low_eq,
    show (arc Γ B).k = kind B.C by rfl,straight_eq]
  simp only [tile,Cell.edge,scale_eq,Pole.cache_eq,stash_eq]
  rfl

end FastCheck


end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
