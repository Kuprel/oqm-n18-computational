import N18.Radial.ChartFirstValid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Pool

variable (G : Engine) (B : Series.Block) (η : ℚ) (c s depth : ℕ) (extra : Bool)

def atTest {r : Fin 13 → ℕ} {k : ℕ}
    (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Fast.Cache 13 Fast.Word)
    (I : Fast.Input) (J : Fast.Edges.Store) (M : Fast.Market) (p : Fast.Test) :=
  match p.proof with
  | none => false
  | some T =>
    decide (p.t ≤ 1000000) &&
    Pooled.atPoint D U dy I J M (Fast.Word.encode (Pay.ratio c)) (Fast.Word.encode (Pay.ratio p.t))
      T.prior extra depth 45000 (Fast.Word.encode (Pay.ratio T.gamma)) (fits s 13500 T.gamma η)

def pooled (ps : List Fast.Test) :=
  let L := Lattice.design s
  let D := Fast.fresh L
  let I := input G B L
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let M := Fast.formMarket (G.A c)
  let U := allowance D
  decide (0 < s ∧ c ≤ 70000 ∧ Pay.resolution c ≤ G.d) &&
    ps.all (atTest (r:=L.rows) (k:=L.cols) η c s depth extra D U (Base.vertical L) I J M)


theorem pooled_ok (ts : List ℕ) (ps : List Fast.Test) (e : ps.map Fast.Test.t = ts)
    (h : pooled G B η c s depth extra ps = true) : Pool.ForTilts G B η c ts := by
  intro t ht
  rw [← e] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  simp only [pooled,Fast.fresh_ok,input_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hc,hr⟩,h⟩ := h
  have v := List.all_eq_true.mp h p hp
  unfold atTest at v
  split at v
  · contradiction
  · rename_i T _
    rw [Bool.and_eq_true,decide_eq_true_eq] at v
    have h' := v.2
    erw [Pooled.atPoint,check_ok (r:=(Lattice.design s).rows) (k:=(Lattice.design s).cols)] at h'
    intro Y ps hg hu hp E ha hw
    exact valid (γ:=T.gamma) (P:=T.prior) (extra:=extra) (depth:=depth)
      hc hr v.1 hs h' hg hu hp ha hw

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
