import N18.Radial.ChartMidShelf

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate
open N18.Radial.Fast (cache)

namespace Shelf

def locate (C : Keys) (k : Key) :=
  ((List.finRange 22).find? fun i => decide (C.get i = k)).getD 0

def target (C : Keys) (k : Bool) (q : Patch) : Link :=
  ⟨locate C (Bank.left q),locate C (Bank.right q),Coeff.fromPair k q,
    (q.a+q.b+q.c)*q.v.mass,(q.a+q.b+q.c)*q.u.mass⟩

theorem target_eq (k : Bool) : target labels k = link k := by
  funext q
  simp only [target,locate,labels,Fast.cache_ok,link,index]

def K (C : Keys) (w : Site) : Mat 88 88 :=
  let l := lowPairs.map (target C true)
  let h := (Site.patches w.outer).map (target C false)
  let x := Whole.ratio w
  Mat.save fun i j => Fixed.Circle.round (Whole.tune x l h i j)

def q (C : Keys) (i : Fin 88) :=
  let a := C.get (index88.symm i).1
  let v := if (a.straight,a.positive) = (true,true) then
    min a.m (19/200) / ((19/200)*(381/400)) else 0
  if (index88.symm i).2 = 0 then Whole.scale qden v else 0

def z (C : Keys) (i : Fin 88) :=
  let a := C.get (index88.symm i).1
  Whole.scale zden (if (index88.symm i).2 = 0 then a.node.mass else 0)

def adjacent (C : Keys) (i j : Fin 22) : ℤ :=
  let a := C.get i
  let b := C.get j
  if i = j then Whole.scale 6000 (a.r-a.l) else
    if i.val+1=j.val then Whole.scale 3000 (a.r-a.m) else
      if j.val+1=i.val then Whole.scale 3000 (b.r-b.m) else 0

def identity (C : Keys) (i : Fin 22) := ((C.get i).straight,(C.get i).positive)

def basis (C : Keys) (i j : Fin 22) (a b : Fin 4) : ℤ :=
  if identity C i = identity C j then
    if a = b then adjacent C i j * (if a = 0 then 2 else 1) else 0
  else 0

def G (C : Keys) (i j : Fin 88) :=
  basis C (index88.symm i).1 (index88.symm j).1 (index88.symm i).2 (index88.symm j).2

def geometry (C : Keys) (w : Site) : Geometry :=
  ⟨K C w,Mat.save (G C),cache (z C),cache (q C)⟩

theorem z_eq : z labels = Whole.z := by
  funext i
  simp only [z,Whole.z,whole,labels,Fast.cache_ok]

theorem geometry_eq (w : Site) : geometry labels w = Whole.data w := by
  have ei : identity labels = key := by
    funext i
    simp only [identity,key,labels,Fast.cache_ok]
  have ea : adjacent labels = Whole.adjacent := by
    funext i j
    simp only [adjacent,Whole.adjacent,labels,Fast.cache_ok]
  have a : G labels = Whole.G := by
    funext i j
    simp only [G,Whole.G,basis,Whole.basis,ei,ea]
  have b : q labels = Whole.q := by
    funext i
    simp only [q,Whole.q,north,labels,Fast.cache_ok]
  simp only [geometry,K,Whole.data,Whole.K,a,b,z_eq,target_eq]

end Shelf

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
