import N18.Radial.ChartMidDispatchPatchAmount

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem member (a : Axis) : a ∈ allAxes := by
  rcases a with ⟨j,b,k⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_flatMap.mpr
    ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩⟩⟩

theorem enough {q D : Sheet 1} {n : ℕ} {V : Sheet n} (h : 0 < n)
    (s : sufficient q D V = true) (a : Axis) :
    V.atKey (topIndex h) a ≤ q.atKey 0 a ∧ (D.atKey 0 a = 0 ∨ V.atKey (botIndex h) a = 0) := by
  rw [sufficient,dif_pos h] at s
  exact of_decide_eq_true (List.all_eq_true.mp s a (member a))

theorem patch_paid {A : Bin} {vs : Array Level} (h : 0 < vs.size)
    {t z : List Note} {q : Sheet 1} {V : Sheet vs.size}
    (top : ∀ e ∈ t, Upper (PriceRows.table q) e)
    (bot : ∀ e ∈ z, Lower e) (tz : Tracks A.bottom z)
    (s : sufficient q A.bottom.view V = true)
    (all : (List.finRange vs.size).all
      (fun k => vs[k].bids.all (fun x => Till.paid (PriceRows.table V) (x,k))) = true) :
    Dispatch.accepted V (patch vs t z h) := by
  intro y hy
  rcases List.mem_append.mp hy with m|m
  · rcases List.mem_append.mp m with u|u
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp u
      exact upper_paid _ _ _ (fun a => (enough h s a).1) (top _ he)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp u
      exact lower_paid bot _ _ (fun a => by rw [← tz a]; exact (enough h s a).2) he
  · exact Dispatch.paid_marks vs _ all _ m


end N18.Radial.Fast.Refine.Latitude.Streaming
