import N18.Radial.ChartMidBisector

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

def rayCount (f : ℕ → ℤ) (I : Span) :=
  max 1 (lastRay f I - firstRay f I)

theorem rays_ok {f : ℕ → ℤ} {I : Span} {x : ℝ}
    (hf : ∀ i ≤ 4096, f i = beam i) (hx : I.Holds x) :
    let j := firstRay f I
    let n := rayCount f I
    j+n ≤ 4096 ∧ 0 < n ∧ arccos x ∈ Icc (aim j) (aim (j+n)) := by
  obtain ⟨a,b⟩ := firstRay_ok hf hx
  obtain ⟨c,d⟩ := lastRay_ok hf hx
  dsimp only [rayCount]
  refine ⟨by omega,by omega,b,d.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) pi_pos.le

def shelf {α : Type} (f : ℕ → α) : ℕ → α :=
  let t := Array.ofFn (fun i : Fin 4097 => f i.val)
  fun j => if h : j < t.size then t[j] else f j

theorem shelf_eq {α : Type} (f : ℕ → α) (j : ℕ) : shelf f j = f j := by
  unfold shelf
  split
  · simp
  · rfl

structure Rays where
  axis : Bool → MidCalc.Axis
  key : ℕ → ℤ
  row : Bool → ℕ → Track

def Rays.Valid (U : Rays) (w : Site) :=
  (∀ a, U.axis a = w.axisWords a) ∧
  (∀ i ≤ 4096, U.key i = beam i) ∧
  ∀ a i, i ≤ 4096 → U.row a i = Cosine.ray (w.family a) i

def plain (w : Site) : Rays :=
  ⟨w.axisWords,beam,fun a => Cosine.ray (w.family a)⟩

theorem plain_ok (w : Site) : (plain w).Valid w :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

def library (w : Site) : Rays :=
  let f := shelf beam
  let l := w.axisWords true
  let r := w.axisWords false
  let a := shelf (fun j => MidCalc.sample l.data (f j))
  let b := shelf (fun j => MidCalc.sample r.data (f j))
  ⟨fun s => if s then l else r,f,fun s => if s then a else b⟩

theorem library_ok (w : Site) : (library w).Valid w := by
  simp only [Rays.Valid,library,shelf_eq]
  refine ⟨fun s => ?_,fun i _ => trivial,fun s i _ => ?_⟩
  · cases s <;> rfl
  · cases s <;> simp only [Bool.false_eq_true,if_true,if_false,shelf_eq] <;> rfl

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
