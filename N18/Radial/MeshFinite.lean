import N18.Radial.MeshFeatures
import N18.Radial.MeshCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh.Grid
open N18.Interpolation.LabelLaw.Ball.Offers

variable {K : Type} {S : List Node}

def support (S : List Node) (ps : List Patch) :=
  ∀ q ∈ ps, q.u ∈ S ∧ q.v ∈ S

theorem pad_joint {ps : List Patch} (hs : support S ps) (W : K → ℝ)
    (H : K → Slices) (x y : K) (b : Bool) :
    jointSum b (pad S W H x true true) (pad S W H y) ps =
      jointSum b (H x true true) (H y) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨ha,hb⟩ := hs p List.mem_cons_self
    have h := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    simp only [jointSum,Patch.joined,h,pad_inside ha,pad_inside hb]

theorem pad_eq {ps : List Patch} (h : support S lowPairs) (h' : support S ps)
    (W : K → ℝ) (H : K → Slices) (r : ℝ) :
    contribution (pad S W H) r ps = contribution H r ps := by
  funext p
  unfold contribution
  rw [pad_joint h,pad_joint h']

def nodes (ps : List Patch) : List Node := ps.map Patch.u ++ ps.map Patch.v

theorem listed (ps : List Patch) : support (nodes ps) ps := by
  intro p hp
  exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩),
    List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩

theorem joined (ps : List Patch) :
    support (nodes lowPairs ++ nodes ps) lowPairs ∧ support (nodes lowPairs ++ nodes ps) ps := by
  constructor
  · intro p hp
    exact ⟨List.mem_append_left _ (listed _ p hp).1,List.mem_append_left _ (listed _ p hp).2⟩
  · intro p hp
    exact ⟨List.mem_append_right _ (listed _ p hp).1,List.mem_append_right _ (listed _ p hp).2⟩

end Mesh.Grid
end
end N18.Interpolation.LabelLaw.Ball
