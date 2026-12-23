import N18.Radial.ChartMidShortGramProof
import N18.Radial.ChartMidBatch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (at4 save4 Four)

def layer (i : Fin 13) (p : Fast.Pair) : Strip := ⟨p.1,p.2,i⟩

structure Focus where
  field : Raster
  a : Limb.Prepared
  b : Limb.Prepared

def focus (w : Site) : Focus :=
  let p := Raster.ofSite w
  ⟨p,Limb.prepare (p.axis.get true),Limb.prepare (p.axis.get false)⟩

theorem Focus.axes (w : Site) :
    (focus w).a = Limb.prepare (w.axisWords true) ∧
    (focus w).b = Limb.prepare (w.axisWords false) := by
  have h (s) : (Raster.ofSite w).axis.get s = w.axisWords s := (Raster.valid w).1 s
  simp only [focus,h,and_self]

def roles (i : Fin 13) (c : Fast.Pair → Choice) :=
  save4 fun p => (layer i p).role (c p)

def quartet (U : Focus) (E : Edges) (i : Fin 13) (c : Fast.Pair → Choice) :
    Four Summary :=
  let J := E.formula.2
  let t := Limb.tables U.a U.b (knots (J.compass E.a E.b)) (knots (J.compass E.c E.d))
    (Fast.cache J.masses) (roles i c)
  save4 fun p =>
    let h := U.field.rays.levels E ((layer i p).branch (c p))
    ⟨at4 t p,h.low,h.high⟩

theorem quartet_eq (w : Site) (E : Edges) (i : Fin 13)
    (c : Fast.Pair → Choice) (p : Fast.Pair) :
    at4 (quartet (focus w) E i c) p =
      (Raster.ofSite w).rays.summary w (layer i p) E (c p) := by
  simp only [quartet,Fast.save4_ok,(Focus.axes w).1,(Focus.axes w).2,Limb.tables_eq,
    roles]
  rfl

theorem quartet_ok {w : Site} {E : Edges} {P : Pane}
    (hw : w.Valid) (ht : w.Tables) (p : P.Good) (h : E.Matches P 13) (f : E.fits 16)
    (i : Fin 13) (c : Fast.Pair → Choice) (s : Fast.Pair) (n : ℕ) :
    Accurate w (layer i s) P (at4 (quartet (focus w) E i c) s) n := by
  rw [quartet_eq]
  exact Rays.summary_ok hw ht (Raster.valid w) p h f _ _ n

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
