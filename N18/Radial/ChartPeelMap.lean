import N18.Radial.ChartPeelPiece

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


namespace BoxData
variable (D : BoxData) (B : Tiny.Panel) (v : Axis → ℚ)

def sweep : List ℚ → ℚ → Axis → ℚ
  | [], l => D.take B v l B.ring.span
  | t :: ts, l => D.take B v l (max 0 t) + sweep ts (max 0 t)

def total (n : ℕ) (cuts : Tiny.Panel → List ℚ) (i : Axis) : ℚ :=
  ((Tiny.Panel.all n).map fun P => D.sweep P v (cuts P) 0 i).sum

variable {D B v} {Q : Scenario} {K : Rates}

theorem swept (a : D.Good Q) (h : B.good) (v : Axis → ℚ)
    (ts : List ℚ) {l : ℚ} (hl : 0 ≤ l) :
    Charges (target Q B (vector v) l (width B)) (vector (D.sweep B v ts l)) := by
  induction ts generalizing l with
  | nil => exact take_ok a h hl B.ring.span v
  | cons t ts ih =>
    have s := Peel.split Q B (vector v) l (↑(max 0 t) : ℝ) (width B)
      (take_ok a h hl (max 0 t) v) (ih (le_max_left _ _))
    intro i
    simpa only [vector,sweep,Pi.add_apply,Rat.cast_add] using s i

theorem covered (a : D.Good Q) (v : Axis → ℚ) (n : ℕ) (cuts : Tiny.Panel → List ℚ) :
    Charges (sublevel inside Q.f (vector v)) (vector (D.total v n cuts)) := by
  have s := panels Q (vector v) n (fun P => vector (D.sweep P v (cuts P) 0))
    (fun P hp => by
      simpa only [Rat.cast_zero] using swept a (Tiny.Panel.all_good P n hp) v (cuts P) (le_refl (0:ℚ)))
  intro i
  simpa only [vector,total,Rat.cast_list_sum,List.map_map,Function.comp_def] using s i

def refineMass (m z : Axis → ℚ) (i : Axis) := min (m i) (z i)

theorem next (a : D.Good Q) {m : Axis → ℚ} (prev : Ceiling K Q (vector m))
    (p : Upper K (vector m) (vector v)) (n : ℕ) (cuts : Tiny.Panel → List ℚ) :
    Ceiling K Q (vector (refineMass m (D.total v n cuts))) := by
  intro A h i
  simpa only [vector,refineMass,Rat.cast_min] using prev.step p (covered a v n cuts) A h i

end BoxData

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball
