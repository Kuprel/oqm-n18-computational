import N18.Radial.ChartFirstDualValid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Dual
open Pool

variable (G : Engine) (B : Series.Block) (η : ℚ) (c s depth : ℕ) (extra : Bool)

def capAt {r : Fin 13 → ℕ} {k : ℕ}
    (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Fast.Cache 13 Fast.Word)
    (I : Fast.Input) (J : Fast.Edges.Store) (M : Fast.Market) (p : Fast.Test) :=
  match p.proof with
  | none => false
  | some T =>
    decide (p.t ≤ 1000000) &&
    Cap.atPoint D U dy I J M weights (Fast.Word.encode (Pay.ratio c)) (Fast.Word.encode (Pay.ratio p.t))
      T.prior extra depth 45000 (Fast.Word.encode (Pay.ratio T.gamma)) (fits s 13500 T.gamma η)

def capGroup (ps : List Fast.Test) :=
  let L := Lattice.design s
  let D := Fast.fresh L
  let I := input G B L
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let M := Fast.formMarket (G.A c)
  let U := allowance D
  decide (0 < s ∧ c ≤ 70000 ∧ Pay.resolution c ≤ G.d) &&
    ps.all (capAt (r:=L.rows) (k:=L.cols) η c s depth extra D U (Base.vertical L) I J M)


theorem capGroup_ok (ts : List ℕ) (ps : List Fast.Test) (e : ps.map Fast.Test.t = ts)
    (h : capGroup G B η c s depth extra ps = true) : Pool.ForTilts G B η c ts := by
  intro t ht
  rw [← e] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  simp only [capGroup,Fast.fresh_ok,input_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hc,hr⟩,h⟩ := h
  have v := List.all_eq_true.mp h p hp
  unfold capAt at v
  split at v
  · contradiction
  · rename_i T _
    rw [Bool.and_eq_true,decide_eq_true_eq] at v
    intro Y ps hg hu hp E ha hw
    exact Dual.valid (γ:=T.gamma) (extra:=extra) (depth:=depth)
      (Rules.quick_pays (Quick.guide T.prior)) hc hr v.1 hs v.2 hg hu hp ha hw

end Dual

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
