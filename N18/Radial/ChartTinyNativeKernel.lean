import N18.Radial.ChartTinyNativeBands

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole.Native

def coeff (c : Coeff) : TinyNative.Coeff := ⟨c.same,c.diff,c.linear,c.square⟩

def entry (b : Bool) (q : Patch) : TinyNative.Entry :=
  ⟨node (left q),node (right q),coeff (Coeff.fromPair b q)⟩

theorem node_inj : Function.Injective node := by
  rintro ⟨s,b,l,m,r⟩ ⟨s',b',l',m',r'⟩ h
  simp only [node,TinyNative.Node.mk.injEq] at h
  simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem index_eq (k : Bank.Key) : TinyNative.index table (node k) = Bank.index k := by
  simp only [TinyNative.index,table,Bank.index,node_inj.eq_iff]

def patches (b : Bool) (ps : List Patch) :=
  (ps.map (entry b)).map (TinyNative.Entry.patch table)

theorem plus_eq (x y : Coeff) : (coeff x).plus (coeff y) = coeff (x.plus y) := rfl

theorem lookup_eq (b : Bool) (ps : List Patch) (i j : KeyId) :
    TinyNative.Coeff.lookup i j (patches b ps) = coeff (Bank.lookup b i j ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [show patches b (p::ps) = (entry b p).patch table :: patches b ps from rfl]
    simp only [TinyNative.Coeff.lookup,ih,Bank.lookup,Bank.locate,
      TinyNative.Entry.patch,entry,index_eq]
    split <;> rfl

theorem apply_eq (c : Coeff) (i j : Slot) :
    (coeff c).apply i j = applyCell c i j := rfl

theorem matrix_eq (b : Bool) (ps : List Patch) :
    (TinyNative.matrix (patches b ps)).val = kernel b ps := by
  simp only [TinyNative.matrix,cache_eq,stash_eq,lookup_eq,plus_eq,apply_eq,
    kernel,cacheAxis_eq,Pole.cache_eq,packed]

end Pole.Native

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
