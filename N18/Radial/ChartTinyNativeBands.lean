import N18.Radial.ChartTinyNativeSums

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole.Native

def node (k : Bank.Key) : TinyNative.Node :=
  ⟨k.straight,k.positive,k.l,k.m,k.r⟩

def table (i : KeyId) := node (catalogue i)

def kind : Circle → TinyNative.Kind
  | .axis => .axis
  | .zero => .zero
  | .half => .half
  | .outer => .outer

def span (Z : Zone) : TinyNative.Band := ⟨kind Z.C,Z.b,Z.l,Z.u⟩

theorem straight_eq (C : Circle) : (kind C).straight = C.straight := by cases C <;> rfl
theorem root_eq (C : Circle) : (kind C).root = C.root := by cases C <;> rfl
theorem sign_eq (C : Circle) : (kind C).sign = polarity C := by cases C <;> rfl
theorem bitSign_eq (b : Bool) : TinyNative.bitSign b = bitSign b := rfl

theorem choice_eq (Z : Zone) : (span Z).choice = Z.choice := by
  simp only [span,TinyNative.Band.choice,Zone.choice,bitSign_eq,root_eq,sign_eq]

theorem radius_eq (Z : Zone) (z : ℚ) : (span Z).radius z = Z.radius z := by
  rw [TinyNative.Band.radius,choice_eq]
  simp only [span,Zone.radius,bitSign_eq,root_eq,sign_eq]

theorem valid_eq (Z : Zone) : (span Z).valid table = Z.valid := by
  rw [TinyNative.Band.valid,radius_eq,radius_eq]
  simp only [span,TinyNative.Band.apart,straight_eq,Zone.valid,aligned,apart,table,node]
  rfl

theorem chain_eq (q : ℚ) (zs : List Zone) :
    TinyNative.chain q (zs.map span) = continuousChain q zs := by
  induction zs generalizing q with
  | nil => rfl
  | cons Z zs ih => rw [List.map_cons,TinyNative.chain,ih,continuousChain]; rfl

theorem selected_eq (s b : Bool) (zs : List Zone) :
    TinyNative.selected s b (zs.map span) = (selected s b zs).map span := by
  induction zs with
  | nil => rfl
  | cons Z zs ih =>
    unfold TinyNative.selected selected at *
    rw [List.map_cons,List.filter_cons,List.filter_cons,ih]
    simp only [span,straight_eq]
    split <;> simp [span]

theorem complete_eq (zs : List Zone) :
    TinyNative.complete table (zs.map span) = complete zs := by
  simp only [TinyNative.complete,complete,List.all_map,Function.comp_def,
    valid_eq,selected_eq,chain_eq]

end Pole.Native

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
