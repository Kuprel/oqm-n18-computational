import N18.Radial.ChartMidTabulate
import N18.Radial.ChartFastBoardProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


variable {n : ℕ} {T : Type}

@[simp] theorem knot_eq (f : Fin n → Bool → T) (i : Fin n) (s : Bool) :
    knot (knots f) i s = f i s := by
  simp only [knot,knots,cache_ok,save2_ok]

@[simp] theorem cell_eq (f : Fin n → Bool → Fin n → Bool → T)
    (i : Fin n) (s : Bool) (j : Fin n) (b : Bool) :
    cell (grid f) i s j b = f i s j b := by
  simp only [cell,grid,knot_eq]

theorem get9_compute (r : Role) (weights : Fin n → ℤ) (p : Grid n SamplePoint) (i j : Fin 9) :
    get9 (r.compute (cache weights) p) i j =
      doubleMean weights fun k s l b =>
        let e := cell p k s l b
        product (product ((r.entry e).get i) ((r.entry e).get j)) e.lat.cos := by
  have h : (cache weights).get = weights := by ext; simp
  simp only [Role.compute,matrix9,get9,cache_ok,h,gramEntry,Role.pack,cell_eq,
    Specimen.save]

theorem tabulate_eq (a b : Axis) (f g : Fin n → Bool → Circle)
    (i j : Fin n) (s c : Bool) :
    cell (tabulate a b (knots f) (knots g)) i s j c = atAngles a b (f i s) (g j c) := by
  simp only [tabulate,cell_eq,knot_eq]

end
end N18.Radial.MidCalc
