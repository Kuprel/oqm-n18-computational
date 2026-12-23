import N18.Radial.ChartMidGroup

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (at4 save4)

theorem joined_group {w : Site} {P : Pane} {L : Strip} {a b : Fast.Four Summary}
    {s : Fast.Pair} {n : ℕ} (z : Bool) (p : P.Good)
    (u : Accurate w L (P.lower z) (at4 a s) n)
    (v : Accurate w L (P.upper z) (at4 b s) n) :
    Accurate w L P (at4 (pairGroup a b) s) (n+1) := by
  rw [pairGroup,Fast.save4_ok]
  exact Accurate.join z p u v

theorem accurate_grid {w : Site} (hw : w.Valid) (ht : w.Tables)
    (i : Fin 13) (s : Fast.Pair) (n : ℕ) {P : Pane} {E : Edges}
    (p : P.Good) (h : E.Matches P (13-2*(n:ℝ))) (f : E.fits 16) :
    Accurate w (layer i s) P (at4 (refineGrid (focus w) i n E) s) (2*n) := by
  induction n generalizing P E with
  | zero =>
    rw [refineGrid,group]
    exact quartet_ok hw ht p (h.mono (by norm_num)) f _ _ _ _
  | succ n ih =>
    rw [refineGrid]
    split
    · have t : 13-2*((n+1:ℕ):ℝ)+1+1 ≤ 13-2*(n:ℝ) := by push_cast; linarith
      have a := Pane.parts p true
      have b := h.parts true
      have c := Edges.half_fit f true
      have u {P : Pane} {E : Edges} (p : P.Good)
          (h : E.Matches P (13-2*((n+1:ℕ):ℝ)+1)) (f : E.fits 16) :=
        joined_group false p
          (ih (Pane.parts p false).1 ((h.parts false).1.mono t) (Edges.half_fit f false).1)
          (ih (Pane.parts p false).2 ((h.parts false).2.mono t) (Edges.half_fit f false).2)
      rw [Nat.mul_succ]
      exact joined_group true p (u a.1 b.1 c.1) (u a.2 b.2 c.2)
    · rw [group]
      exact quartet_ok hw ht p (h.mono (sub_le_self _ (by positivity))) f _ _ _ _

theorem known_grid {w : Site} (hw : w.Valid) (ht : w.Tables)
    (i : Fin 13) (s : Fast.Pair) {P : Pane} {E : Edges}
    (p : P.Good) (h : E.Matches P 2) (f : E.fits 16)
    {n : ℕ} (hn : n ≤ 5)
    (r : inRange E.areaI (at4 (refineGrid (focus w) i n E) s).matrix) :
    Reliable w (layer i s) P (at4 (refineGrid (focus w) i n E) s) E := by
  have t : (2:ℝ) ≤ 13-2*n := by
    have z : (n:ℝ) ≤ 5 := by exact_mod_cast hn
    linarith
  exact (accurate_grid hw ht i s n p (h.mono t) f).reliable (by omega) p h f r

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
