import N18.Radial.ChartHatSum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Bank Fixed Fixed.Circle N18.Interpolation.LabelLaw.Ball.Offers

def interpolate (X : Fin 22 → Interval) (s b : Bool) (i : Fin 13) (H : Interval) :=
  mix (fraction s b i H) (X (startId s b i)) (X (nextId s b i))

theorem incidence_ok {D E : Inputs} {R : Interval} {r : ℝ} {ps : List Patch}
    (hd : D.test true lowPairs = true) (he : E.test false ps = true) (hr : R.Holds r)
    (hp : ps.all matchPair = true) (s b : Bool) (i : Fin 13)
    {x : ℝ} {X : Interval} (h : X.Holds x) (hx : x ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ)) :
    (interpolate (amounts D E R) s b i X).Holds (incidenceField r ps s b x) := by
  rw [field_eq_index hp,hat_sum s b i hx]
  exact (fraction_ok s b i hx h).blend (amounts_ok hd he hr _) (amounts_ok hd he hr _)

namespace Layout
open Real Mesh
variable (L : Layout)

def columnAt (D E : Inputs) (R : Interval) (p : L.Sites) :=
  interpolate (amounts D E R) p.1.1 p.1.2 p.2.1.1 (L.heights p.2.1.1 p.2.1.2.val).1

theorem column_high (c : ℕ) (p : L.Sites) :
    (L.columnAt baseWords highWords (gridRatio c 60000) p).Holds
      (incidenceField (rad c/(3/50)) highPairs p.1.1 p.1.2 (sin (L.position p))) :=
  incidence_ok baseWords_checked highWords_checked (grid_inner c) known_high _ _ _
    (L.heights_ok _ (Nat.le_of_lt_succ p.2.1.2.isLt)).1
    (L.height_range _ (Nat.le_of_lt_succ p.2.1.2.isLt))

theorem column_wide (c : ℕ) (p : L.Sites) :
    (L.columnAt baseWords wideWords (gridRatio c 70000) p).Holds
      (incidenceField (rad c/(7/100)) outerPairs p.1.1 p.1.2 (sin (L.position p))) :=
  incidence_ok baseWords_checked wideWords_checked (grid_outer c) known_wide _ _ _
    (L.heights_ok _ (Nat.le_of_lt_succ p.2.1.2.isLt)).1
    (L.height_range _ (Nat.le_of_lt_succ p.2.1.2.isLt))

end Layout
end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
