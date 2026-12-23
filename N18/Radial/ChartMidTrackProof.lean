import N18.Radial.ChartMidTrack
import N18.Radial.ChartMidCircularProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


theorem read_tracks (a b c d : List ℤ) (hb : a.length = b.length)
    (hc : a.length = c.length) (hd : a.length = d.length) (s v : Bool) :
    (tracks a b c d).map (fun p => p.get s v) =
      if s then (if v then b else a) else (if v then d else c) := by
  induction a generalizing b c d with
  | nil =>
    simp only [List.length_nil,eq_comm (a:=0),List.length_eq_zero_iff] at hb hc hd
    simp [hb,hc,hd,tracks]
  | cons x a ih =>
    cases b with
    | nil => simp at hb
    | cons y b =>
      cases c with
      | nil => simp at hc
      | cons z c =>
        cases d with
        | nil => simp at hd
        | cons w d =>
          simp only [List.length_cons,Nat.succ.injEq] at hb hc hd
          rw [tracks,List.map_cons,ih b c d hb hc hd]
          cases s <;> cases v <;> rfl

theorem read_accumulate (p : List Track) (x a b : ℤ) (s v : Bool) :
    (accumulate x p a b).get s v =
      single x (p.map (fun q => q.get s v)) a b := by
  induction p generalizing a b with
  | nil => cases s <;> cases v <;> rfl
  | cons c p ih =>
    rw [accumulate,List.map_cons,single,← ih]
    cases s <;> cases v <;> rfl

theorem read_sample (p : List Track) (x : ℤ) (s v : Bool) :
    (sample p x).get s v =
      single (clamp x) (p.map (fun q => q.get s v))
        (wave (clamp x) 0) (wave (clamp x) 1) :=
  read_accumulate p (clamp x) _ _ s v

end
end N18.Radial.MidCalc
