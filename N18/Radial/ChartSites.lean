import N18.Radial.ChartAreas

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

variable (L : Layout)

def vertical (i : Fin 13) := gap (tick i.val) (tick (i.val+1)) (L.rows i)

def horizontal := (Interval.pad pi57 1).quo L.cols

def heights (i : Fin 13) (j : ℕ) :=
  sc (subdivide (tick i.val) (tick (i.val+1)) (L.rows i) j)

def bearing (k : ℕ) := (sc (subdivide 0 pi57 L.cols k)).2

theorem vertical_ok (i : Fin 13) : (L.vertical i).Holds (L.dy i) :=
  gap_ok (tick_ok _) (tick_ok _) (L.rp i)

theorem horizontal_ok : L.horizontal.Holds L.dx := by
  have h := pi_ok.enclose.quo (show 0 < (L.cols:ℤ) by exact_mod_cast L.cp)
  rwa [Int.cast_natCast] at h

theorem heights_ok (i : Fin 13) {j : ℕ} (hj : j ≤ L.rows i) :
    (L.heights i j).1.Holds (sin (L.row i j)) ∧ (L.heights i j).2.Holds (cos (L.row i j)) :=
  sc_ok (part_ok (tick_ok _) (tick_ok _) (L.rp i) hj)
    ⟨L.row_low i hj,(L.row_high i hj).trans (by linarith [pi_pos])⟩

theorem bearing_ok {k : ℕ} (hk : k ≤ L.cols) :
    (L.bearing k).Holds (cos (L.col k)) :=
  (sc_ok (part_ok zero_ok pi_ok L.cp hk) (L.col_range hk)).2

def central (i : Fin 13) (j : ℕ) :=
  ((L.vertical i).mul (L.heights i j).2).quo 2

def adjust (i : Fin 13) (j : ℕ) :=
  ((((L.heights i j).1.mul (L.vertical i)).mul (L.vertical i))).quo 6

theorem central_ok (i : Fin 13) {j : ℕ} (hj : j ≤ L.rows i) :
    (L.central i j).Holds (L.core i j) := by
  have p := ((L.vertical_ok i).mul (L.heights_ok i hj).2).quo (by decide : (0:ℤ)<2)
  rwa [Int.cast_ofNat] at p

theorem adjust_ok (i : Fin 13) {j : ℕ} (hj : j ≤ L.rows i) :
    (L.adjust i j).Holds (L.offset i j) := by
  have p := (((L.heights_ok i hj).1.mul (L.vertical_ok i)).mul
    (L.vertical_ok i)).quo (by decide : (0:ℤ)<6)
  rwa [Int.cast_ofNat] at p

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball
