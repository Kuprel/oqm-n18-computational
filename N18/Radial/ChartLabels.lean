import N18.Radial.ChartAngular

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Bank Fixed Fixed.Circle

def startId (s b : Bool) (i : Fin 13) : Fin 22 :=
  if s then
    if b then ![0,1,2,3,3,4,4,5,5,6,6,7,7] i
    else ![9,9,9,9,10,10,11,11,12,12,13,13,14] i
  else if b then (if i.val < 8 then 16 else 17)
  else (if i.val < 8 then 19 else 20)

def nextId (s b : Bool) (i : Fin 13) : Fin 22 := startId s b i + 1

def pairAt (s b : Bool) (i : Fin 13) :=
  let l := startId s b i
  let r := nextId s b i
  let u := catalogue l
  let v := catalogue r
  decide ((u.straight,u.positive)=(s,b) ∧ (v.straight,v.positive)=(s,b) ∧
    u.m ≤ z i.val ∧ z (i.val+1) ≤ v.m ∧ u.r = v.m ∧ v.l = u.m ∧
    0 < ((level r).sub (level l)).a)

def uniqueAt (i : Fin 13) (j : Fin 22) :=
  let u := catalogue j
  decide ((rising i u.node = true ↔ j = nextId u.straight u.positive i) ∧
    (falling i u.node = true ↔ j = startId u.straight u.positive i))

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem pairs : ∀ s b i, pairAt s b i = true := by decide +kernel
theorem unique_ids : ∀ i j, uniqueAt i j = true := by decide +kernel

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
