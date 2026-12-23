import N18.Radial.ChartTinyNativeOffers

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


namespace FastCheck
open Pole.Native
open Cap.FastCheck (board actual all_axis)

theorem allowed_ok {U : Cells} (h : TinyNative.Wing.allowed Pole.Native.table U = true) :
    (∀ i j, actual U i j = actual U j i) ∧ Cap.symm (actual U) ∧ bound (actual U) := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨sym,g,_⟩ := Cap.FastCheck.allowed_ok a
  refine ⟨sym,g,?_⟩
  intro i j hj
  have u := of_decide_eq_true (all_axis (all_axis b i) j) hj
  unfold actual factor Cap.elevation
  unfold Pole.Native.table Pole.Native.node at u
  split_ifs at u ⊢ <;> exact_mod_cast u

def evaluate (D : Ball.Data) (ps : List Patch) (l u : ℚ) (J : Job) :=
  full J.Γ && TinyNative.Wing.check Pole.Native.table (lowPairs.map (Pole.Native.entry true))
    (ps.map (Pole.Native.entry false)) l u (guide J.G) (book Records.polar) (book D)
    (Ring.all.map (arc J.Γ)) tariff capacity J.p J.n

theorem checked {D : Ball.Data} {ps : List Patch} {l u : ℚ} {J : Job}
    (h : evaluate D ps l u J = true) :
    TinyNative.Wing.allowed Pole.Native.table (board ps l u) = true ∧
      validate D (board ps l u) J = true := by
  rw [evaluate,TinyNative.Wing.check] at h
  simp only [stash_eq,build_eq,sweep_eq,finish_all_eq,Bool.and_eq_true] at h
  exact ⟨h.2.1,(Bool.and_eq_true ..).mpr ⟨h.1,h.2.2⟩⟩

end FastCheck

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
