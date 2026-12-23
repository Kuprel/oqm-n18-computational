import N18.Radial.ChartMidRoute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (cache keep save4 at4)

namespace Shelf

abbrev Keys := Fast.Cache 22 Key

def labels : Keys := cache catalogue

def steps (C : Keys) (L : Strip) : MidCalc.Interval :=
  let a := (C.get L.left).m
  let b := (C.get L.right).m
  let t := 1/(b-a)
  ⟨Fixed.Circle.round t,Fixed.Circle.round (-a*t)⟩

theorem steps_eq (L : Strip) : steps labels L = L.steps := by
  simp only [steps,labels,Fast.cache_ok,Strip.steps,Strip.offsetQ,Strip.scaleQ]

abbrev Guide := Fast.Four MidCalc.Interval

def guide (C : Keys) (i : Fin 13) : Guide :=
  save4 fun p => steps C (layer i p)

def tickets (J : Guide) (c : Fast.Pair → Choice) : Fast.Four Role :=
  save4 fun p => ⟨at4 J p,p.1,p.2,c p true,c p false⟩

theorem tickets_eq (i : Fin 13) (c : Fast.Pair → Choice) :
    tickets (guide labels i) c = roles i c := by
  simp only [guide,tickets,Fast.save4_ok,steps_eq,roles,Strip.role]
  rfl

def four (J : Guide) (U : Focus) (i : Fin 13) (E : Edges) : Fast.Four Summary :=
  let c := at4 (choose U E)
  let R := E.formula.2
  let t := Limb.tables U.a U.b (knots (R.compass E.a E.b)) (knots (R.compass E.c E.d))
    (cache R.masses) (tickets J c)
  save4 fun p =>
    let h := U.field.rays.levels E ((layer i p).branch (c p))
    ⟨at4 t p,h.low,h.high⟩

theorem four_eq (U : Focus) (i : Fin 13) (E : Edges) :
    four (guide labels i) U i E = group U i E := by
  simp only [four,tickets_eq,group,quartet]

def grid (J : Guide) (U : Focus) (i : Fin 13) : ℕ → Edges → Fast.Four Summary
  | 0,E => four J U i E
  | n+1,E =>
    if mixed U E then
      let l := E.lower true
      let u := E.upper true
      pairGroup
        (pairGroup (grid J U i n (l.lower false)) (grid J U i n (l.upper false)))
        (pairGroup (grid J U i n (u.lower false)) (grid J U i n (u.upper false)))
    else four J U i E

theorem grid_eq (U : Focus) (i : Fin 13) (n : ℕ) (E : Edges) :
    grid (guide labels i) U i n E = refineGrid U i n E := by
  induction n generalizing E with
  | zero => exact four_eq U i E
  | succ n ih => simp only [grid,refineGrid,ih,four_eq]

def prepare (J : Guide) (U : Focus) (n : ℕ) (i : Fin 13) (E : Edges) : Quilt.ChartBox :=
  let D := grid J U i n E
  let h := E.fits 16 && decide (∀ s : Fast.Pair, inRange E.areaI (at4 D s).matrix)
  let a := circular E.a
  let b := circular E.b
  let c := circular E.c
  let d := circular E.d
  ⟨h,save4 fun s => ⟨corners (at4 J s) a b c d,at4 D s,E.areaI,Edges.drift E.c E.d⟩⟩

theorem prepare_eq (U : Focus) (i : Fin 13) (n : ℕ) (E : Edges) :
    prepare (guide labels i) U n i E = Quilt.prepare U n i E := by
  simp only [prepare,Quilt.prepare,grid_eq]
  simp only [guide,Fast.save4_ok,steps_eq,Strip.packet,MidCalc.panel]

def sheet (G : Lattice.Layout) (w : Site) (n : ℕ) : Quilt.Boxes G :=
  let U := focus w
  let C := labels
  keep fun i =>
    let J := guide C i
    cache fun j => cache fun k => prepare J U n i (Quilt.edges G i j k)

theorem sheet_eq (G : Lattice.Layout) (w : Site) (n : ℕ) :
    sheet G w n = Quilt.sheet G w n := by
  simp only [sheet,Quilt.sheet,prepare_eq]

end Shelf

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
