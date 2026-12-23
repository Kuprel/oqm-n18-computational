import N18.Radial.ChartNorthGround

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First


variable {L : Layout} {F : Field} {a : Fin 13 → ℝ} {n : ℕ} {H : Fast.Cache 13 Fast.Word}
    {X : Base.Data L}

theorem charge (V : Fast.Sheet (n+1)) (depth : ℕ)
    (h : Base.Lower L (Base.read L X) F) (hi : Integrable (realize F) tableLaw)
    (g : Ground L a F) (ha : ∀ i, 0 ≤ a i) (e : ∀ i, (H.get i).interval.Holds (a i))
    (E : Set Table) :
    Step (Book.empty (n+1)) ((Base.prepare L X 0 false depth).collectFloor H V)
      (selected L E) (∫ x in E, realize F x ∂tableLaw) := by
  let p := Base.plane L (Base.read L X) (rad 0)
  let Z := Base.prepare L X 0 false depth
  have b := Base.walk_ok L (Z.stepFloor H V) (Book.empty (n+1))
    (fun v => (p v).moments (L.grid.tile v) v.1 E)
    (fun v => ∫ x in E, localBest L (Base.read L X) a v x ∂tableLaw) (by
      intro B v
      have hW := Base.spacing_ok L X 0 false depth v
      have hQ := Base.quad_ok L X 0 false depth v
      rw [show rad 0 = 0 by norm_num [rad]] at hQ
      exact cover_ok hQ hW (guarantee_ok v hW (ha _) (e _)) v.1 V depth B E)
  rw [Base.sum_moments] at b
  exact b.mono (revenue h g ha hi E)

variable {s : ℕ} {A : Fixed.ArrayK} {r : ℝ} {ps : List Offers.Patch} {E : Set Table}

def verify (X : Base.Data (design s)) (H : Fast.Cache 13 Fast.Word)
    (V : Fast.Sheet (n+1)) (A : Fixed.ArrayK) (depth : ℕ) :=
  let B := (Base.prepare (design s) X 0 false depth).collectFloor H V
  B.verify (allowance (Fast.board (design s))) (Fast.formMarket A) 13500 (First.fits s 0 0 0)

theorem verify_ok {X : Base.Data (design s)} {V : Fast.Sheet (n+1)} {depth : ℕ}
    (hs : 0 < s) (h : Pay.Matrix A r ps)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Offers.Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hl : Base.Lower (design s) (Base.read (design s) X) F)
    (g : Ground (design s) a F) (ha : ∀ i, 0 ≤ a i) (e : ∀ i, (H.get i).interval.Holds (a i))
    (hv : verify X H V A depth = true)
    (hm : MeasurableSet E) (hw : NorthSize.q (Offers.northTag ⁻¹' E) ∈ Icc (rad 0) (rad 13500)) :
    deficit ps r F E ≤ 0 := by
  have hz := charge V depth hl hi g ha e E
  have j := First.priced _ hs h hr hp hi hu (l:=0) (γ:=0) (η:=0) (q:=13500) hv hm hw
  simp only [First.net,show rad 0 = 0 by norm_num [rad],zero_mul,sub_zero,
    Rat.cast_zero,neg_zero] at j
  exact j hz

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
