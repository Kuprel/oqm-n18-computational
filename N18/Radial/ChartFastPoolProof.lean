import N18.Radial.ChartFastPool
import N18.Radial.ChartFastSweepProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


variable {T : Type}

@[simp] theorem save2_ok (f : Bool → T) : (save2 f).get = f := by
  funext b
  cases b <;> rfl

@[simp] theorem save4_ok (f : Pair → T) : at4 (save4 f) = f := by
  funext ⟨a,b⟩
  cases a <;> cases b <;> rfl

@[simp] theorem precalc_ok (f : Matrix) : diagWith (precalc f) f = f := by
  funext i j
  simp only [diagWith,precalc,save4_ok]
  split
  · subst j
    rfl
  · rfl

@[simp] theorem packed_ok (B : Band) (a : Bool) : at4 (B.packedDirections a) = B.dx a := by
  rw [Band.packedDirections,save4_ok]; rfl

@[simp] theorem cached_ok (B : Band) (a : Bool) : B.cached a = B.geometry a := by
  simp [Band.cached,Band.geometry]

@[simp] theorem snapshot_ok (A : Anchor) (W : Sizes) (a : Bool) (d : Word) (p : Attitude) (r : Word) :
    snapshot A W a d p r = sample A W a d p r := by
  rw [snapshot,sample,cached_ok]

@[simp] theorem store_ok (F : Sweep) : F.store = F := by simp [Sweep.store]

theorem actual_eq (F : Sweep) (top : Bool) (L : Line) (W : Sizes) (y : Word) :
    at4 ((F.row top L W).actual y) = F.line top L W y := by
  simp only [Row.actual,Sweep.row,save4_ok,save2_ok,snapshot_ok,
    Sweep.line,Sweep.run,memo2_eq]

theorem checked (F : Series.Formula) (i : Fin 13) (δ : Pair → ℤ) (top : Bool)
    (L : Line) (W : Sizes) (y : Word) (g : Pair) :
    at4 (((encodeSweep F i δ).store.row top L W).actual y) g =
      if top then F.upper (L.anchor y).see W.see g
      else F.lower (L.anchor y).see W.see g i (δ g) := by
  rw [store_ok,actual_eq,line_eq]

end N18.Radial.Fast
