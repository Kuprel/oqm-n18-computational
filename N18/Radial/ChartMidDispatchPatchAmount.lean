import N18.Radial.ChartMidDispatchPatch

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem slice_size {A : Bin} {vs : Array Level} {z : List Note}
    (s : Slice z A.queue vs.toList [⟨A.top.view,#[]⟩]) : 1 < vs.size := by
  obtain ⟨x,ys,e,_⟩ := s
  have sz := congrArg List.length e
  simp only [Array.length_toList,List.length_cons,List.length_append,List.length_nil] at sz
  omega

theorem patch_amount {A : Bin} {vs : Array Level} {t z : List Note}
    (s : Slice z A.queue vs.toList [⟨A.top.view,#[]⟩]) (h : 0<vs.size)
    (u : Tracks A.top t) (k : Fin vs.size) (a : Axis) :
    Dispatch.amount (patch vs t z h) k a = (Dispatch.sheet vs).atKey k a := by
  have sz := slice_size (A:=A) (vs:=vs) s
  obtain ⟨x,ys,e,r,v,_⟩ := s
  rw [patch,Dispatch.amount_append,Dispatch.amount_append,
    Dispatch.mark_amount,Dispatch.mark_amount,Dispatch.marks,
    Dispatch.numbered_amount vs _ (List.nodup_finRange _),if_pos (List.mem_finRange k),
    Dispatch.sheet,Sheet.atKey_ok]
  simp only [← Fin.val_inj,topIndex,botIndex]
  rcases lookup vs _ _ _ e k with ⟨b,f⟩|⟨b,f⟩|⟨b,c,f⟩
  · rw [if_neg (by omega),if_pos (by omega),zero_add,f,r a]
  · rw [if_pos (by omega),if_neg (by omega),add_zero,f]
    simpa [Dispatch.total] using (u a).symm
  · rw [if_neg (by omega),if_neg (by omega),zero_add,zero_add,v _ f a]


end N18.Radial.Fast.Refine.Latitude.Streaming
