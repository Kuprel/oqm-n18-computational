import N18.Radial.ChartFirstShortProbe
import N18.Radial.ChartFirstShortReadProof

namespace N18.Radial.Fast.ShortProduct

theorem checkRoot_eq (n k : ℕ) : checkRoot n k = n.sqrt := by
  unfold checkRoot
  split
  · rename_i h
    apply le_antisymm
    · by_contra! g
      have u : n.sqrt.succ ≤ k := g
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul u u).trans h.1)) (Nat.lt_succ_sqrt n)
    · by_contra! g
      have u : k+1 ≤ n.sqrt := g
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul u u).trans (Nat.sqrt_le n))) h.2
  · rfl

theorem root_eq (x : ℤ) : root x = Word.root x := by
  simp only [root,Word.root,checkRoot_eq]

theorem normal_eq (x : Word) : normal x = x.normal := by
  simp only [normal,Word.normal,Word.sqrt0,mul_eq,root_eq]

theorem project_eq (A : Anchor) (d : Attitude) : project A d = A.project d := by
  simp only [project,Anchor.project,mul_eq]

theorem factor_eq (x y : Word) : factor x y = x.prod y := by
  simp only [factor,mul_eq,Word.prod]
  split <;> rfl

theorem directions_eq (B : Band) (v : Vector) : directions B v = B.directionsAt v := by
  simp only [directions,Band.directionsAt,normal_eq,factor_eq,mul_eq]

theorem curve_eq (B : Band) (v : Vector) (h u : Matrix) :
    curve B v h u = precalc (B.live v h u) := by
  simp only [curve,precalc,Band.live,Band.spatial,Band.middle,factor_eq,mul_eq]

theorem refresh_eq (F : Frame) (y p x : Word) : refresh F y p x = F.refresh y p x := by
  simp only [refresh,Frame.refresh,directions_eq,curve_eq]

theorem probe_eq (F : Frame) (A : Anchor) (r y p : Word) :
    probe F A r y p = F.probe A r y p := by
  simp only [probe,Frame.probe,nearbyX,refresh_eq,project_eq,normal_eq,mul_eq]

theorem samples_eq (U : RowFrame) (y : Word) : samples U y y.normal = U.samples y := by
  simp only [samples,RowFrame.samples,probe_eq]

theorem totals_eq (U : RowFrame) (J : Edges.Store) (y : Word) :
    totals U J y y.normal = costs U J y := by
  simp only [totals,samples_eq,costs]

theorem fields_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c)
    (A : Input) (b t : Word) (top : Bool) (J : Edges.Store) :
    fields D A b t top J = Limb.prices D A b t top J := by
  rw [← prices_eq]
  simp only [fields,prices,cache_ok,normal_eq,totals_eq]

end N18.Radial.Fast.ShortProduct
