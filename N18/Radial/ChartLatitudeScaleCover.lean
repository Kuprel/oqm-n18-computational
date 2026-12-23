import N18.Radial.ChartLatitudeScaleFee

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


open N18.Radial.TinyNative.Delta.Vary

def ledger (m : ℚ) (r : TinyNative.Delta.Rates) (g : Base) (p : Values) (P : Route) :=
  (plots P).map fun y => kept m Native.table r g p (directions y.b) y.l y.u

def ready (r : TinyNative.Delta.Rates) (g : Base) (p : Values) (P : Route) :=
  (plots P).all fun y => enough Native.table r g p (directions y.b) y.l y.u

def late (T : Tilt) (m : ℚ) (g : Base) (B : Panel) (l u : ℚ) :=
  piece T B l u \ early T m g B l u

theorem finish_one {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel}
    {l u m : ℚ} {p : Values} (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hp : Grounded p) (ha : Alone p) (h₀ : 0 ≤ l) (hl : l < u)
    (hm : 0 < m) (hc : Q.T.c ≤ m) (ho : enough Native.table r g p (directions B) l u = true)
    (hv : Ordered (kept m Native.table r g p (directions B) l u)) :
    Cover (Q.residual (vector p)) (regular (late Q.T m g B l u))
      [kept m Native.table r g p (directions B) l u] := by
  have he : (kept m Native.table r g p (directions B) l u).frac = 1 := by
    simp only [kept]
    split <;> rfl
  refine (kept_good h k hb hp ha h₀ hl hm hc ho hv).solo.restrict ?_
  rintro x ⟨⟨hx,hz⟩,hi⟩
  have hv' : (l:ℝ) + shift Q.T m g B l u < (B.strip Q.T).y x.1.1 := by
    by_contra! hn
    exact hz ⟨hx,hx.1.1,⟨hx.1.2.1.1,hn⟩,hx.1.2.2⟩
  rw [he,Rat.cast_one]
  have hr : 0 < (u:ℝ)-l := sub_pos.mpr (Rat.cast_lt.mpr hl)
  refine ⟨⟨hx.1,hi⟩,div_pos (sub_pos.mpr hv') hr,(div_le_one hr).mpr ?_⟩
  exact sub_le_sub hx.1.2.1.2 (le_add_of_nonneg_right (shift_nn ..))

theorem finish_all {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {m : ℚ}
    {p : Values} {P : Route} {A : Set Table}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true) (hp : Grounded p) (ha : Alone p)
    (hm : 0 < m) (hc : Q.T.c ≤ m) (ho : ready r g p P = true)
    (hv : checkBlocks (ledger m r g p P) = true) (hmA : MeasurableSet A) :
    Covered (Q.residual (vector p)) (A \ removed Q.T m g P) (ledger m r g p P) := by
  let F := fun y : Plot => late Q.T m g y.b y.l y.u
  let W := fun y : Plot => kept m Native.table r g p (directions y.b) y.l y.u
  refine ⟨regular (merge (plots P) F),?_,?_⟩
  · have e : ledger m r g p P = (plots P).flatMap (fun y => [W y]) := by
      unfold ledger
      generalize plots P = L
      induction L with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons,List.flatMap_cons,List.singleton_append,ih]; rfl
    rw [e]
    refine merge_cover ?_
    intro y hy
    obtain ⟨hb,h₀,hl⟩ := plots_ok ok hy
    exact finish_one h k hb hp ha h₀ hl hm hc (List.all_eq_true.mp ho y hy)
      (by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv (W y) (List.mem_map.mpr ⟨y,hy,rfl⟩)))
  filter_upwards [ae_restrict_mem (hmA.diff (removed_meas Q.T m g P)),
    ae_restrict_of_ae (plots_cover Q.T ok),ae_restrict_of_ae Mesh.almost] with x hx ht hi
  obtain ⟨y,hy,hv'⟩ := ht
  exact ⟨⟨y,hy,hv',fun e => hx.2 ⟨y,hy,e⟩⟩,hi⟩

end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
