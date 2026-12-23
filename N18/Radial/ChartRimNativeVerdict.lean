import N18.Radial.ChartRimNativeTransfer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Cap Pole

namespace FastCheck
open Pole.Native Cap.FastCheck

theorem build_eq (G : Guide) (D : Ball.Data) (Γ : Grid) :
    TinyNative.Rim.build Pole.Native.table (guide G) (book Records.polar) (book D)
      (Ring.all.map (arc Γ)) = Cap.FastCheck.raw (batches G D Γ) := by
  simp only [TinyNative.Rim.build,Cap.FastCheck.raw,batches,List.map_map,Function.comp_def]
  refine List.map_congr_left ?_
  intro B _
  rw [show (arc Γ B).k = kind B.C by rfl,book_eq,book_eq,
    show (arc Γ B).cells = (Γ B).map piece by rfl]
  simp only [List.map_map,Function.comp_def,item_eq]

def evaluate (D : Ball.Data) (ps : List Patch) (l u : ℚ) (J : Job) :=
  full J.Γ && TinyNative.Rim.check Pole.Native.table (lowPairs.map (Pole.Native.entry true))
    (ps.map (Pole.Native.entry false)) l u (guide J.G) (book Records.polar) (book D)
    (Ring.all.map (arc J.Γ)) tariff J.p J.n

theorem checked {D : Ball.Data} {ps : List Patch} {l u : ℚ} {J : Job}
    (h : evaluate D ps l u J = true) :
    TinyNative.Rim.allowed Pole.Native.table (board ps l u) = true ∧
      validate D (board ps l u) J = true := by
  rw [evaluate,TinyNative.Rim.check] at h
  simp only [stash_eq,build_eq,Cap.FastCheck.peel_eq,finish_all_eq,Bool.and_eq_true] at h
  exact ⟨h.2.1,(Bool.and_eq_true ..).mpr ⟨h.1,h.2.2⟩⟩

end FastCheck


end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
