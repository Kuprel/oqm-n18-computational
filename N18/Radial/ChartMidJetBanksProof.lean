import N18.Radial.ChartMidJetBanksRead
import N18.Radial.ChartMidJetIndexProof
import N18.Radial.ChartMidJetRampProof

namespace N18.Radial.Fast.ShortProduct.Banks

open Edges DirectPath

def requestOf (neg : Bool) (r : Route) (m : Mark) : Request :=
  if neg then .left r m else .right r m

theorem joined_eq {neg : Bool} {m : Mark} {e : Junction} (r : Route)
    (hq : DirectPath.select 11 m = some e) (t : Table) (i : PairIndex)
    (h : (segment neg e.key t i).valid = true) :
    joined neg t (member true e.l (segment neg e.key t i))
      (member false e.r (segment neg e.key t i)) = Edges.fetch t i (requestOf neg r m) := by
  rw [← Borrow.fetch_eq]
  cases neg
  · cases g : i.pos with
    | none => simp [segment,g] at h
    | some k =>
      cases v : junction 11 e.key t.pos k with
      | none => simp [segment,g,v] at h
      | some u =>
        cases u with
        | tip => simp [segment,g,v] at h
        | node ls rs a b =>
          have f := cross_ok 11 m e t.pos k ls rs a b hq v
          simp only [joined,member,segment,g,Bool.false_eq_true,if_true,if_false,Option.bind,
            v,Bool.false_and,f,requestOf,Borrow.fetch,Borrow.reach]
  · cases g : i.neg with
    | none => simp [segment,g] at h
    | some k =>
      cases v : junction 11 e.key t.neg k with
      | none => simp [segment,g,v] at h
      | some u =>
        cases u with
        | tip => simp [segment,g,v] at h
        | node ls rs a b =>
          have f := cross_ok 11 m e t.neg k ls rs a b hq v
          simp only [joined,member,segment,g,Bool.false_eq_true,if_true,if_false,Option.bind,
            v,Bool.true_and,f,requestOf,Borrow.fetch,Borrow.reach]

theorem read_eq {neg : Bool} {m : Mark} {e : Junction} (r : Route)
    (hq : DirectPath.select 11 m = some e) (l : Lookup) (t : Library) (s : Shelf)
    (h : valid (group neg e.key t s) = true) :
    read neg l t (gather (group neg e.key t s) true e.l)
      (gather (group neg e.key t s) false e.r) = Fused.read t s l (requestOf neg r m) := by
  simp only [valid,group,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  simp only [read,group,gather,Fused.read,Fused.measure,Ramp.blend_eq,
    joined_eq r hq t.val.base s.v₀ h₀,
    joined_eq r hq t.val.dest s.v₁ h₁,
    joined_eq r hq t.dx.base s.x₀ h₂,
    joined_eq r hq t.dx.dest s.x₁ h₃,
    joined_eq r hq t.dxx.base s.xx₀ h₄,
    joined_eq r hq t.dxx.dest s.xx₁ h₅,
    joined_eq r hq t.dc s.c h₆,
    joined_eq r hq t.dcx s.cx h₇]

theorem collect_eq {neg : Bool} {m : Mark} {e : Junction} (r : Route)
    (hq : DirectPath.select 11 m = some e) (l : Lookup) (t : Triple Library) (s : Triple Shelf)
    (h : (pack (sheets neg e.key t s)).n > 0) :
    collect neg l t (groupAt (sheets neg e.key t s) true e.l)
      (groupAt (sheets neg e.key t s) false e.r) =
      Fused.sample t s l (requestOf neg r m) := by
  simp only [pack] at h
  split at h
  · rename_i hv
    simp only [sheets,Bool.and_eq_true] at hv
    simp only [collect,groupAt,sheets,Fused.sample,
      read_eq r hq l t.base s.base hv.1.1,read_eq r hq l t.lat s.lat hv.1.2,
      read_eq r hq l t.axis s.axis hv.2]
  · omega

end N18.Radial.Fast.ShortProduct.Banks
