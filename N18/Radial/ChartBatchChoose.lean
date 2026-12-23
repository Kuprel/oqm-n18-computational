import N18.Radial.ChartBatchWalk

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


def search {n : ℕ} (cost : Fin n → ℤ) (m : ℤ) :
    ℕ → Fin n → Fin n → Fin n × Fin n
  | 0,i,j => (i,j)
  | fuel+1,i,j =>
    if j.val ≤ i.val + 1 then (i,j) else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      if cost k ≤ m then search cost m fuel k j else search cost m fuel i k

variable {n : ℕ}

def choose (cost : Fin (n+1) → ℤ) (m w : ℤ) : Share (Fin (n+1)) :=
  let top := Fin.last n
  if cost top ≤ m then ⟨top,top,w⟩ else
    let p := search cost m 16 0 top
    let x := cost p.1
    let y := cost p.2
    let v := if x ≤ m ∧ m < y then up ((y-m)*w) (y-x) else w
    ⟨p.1,p.2,max 0 (min v w)⟩

theorem choose_ok (cost : Fin (n+1) → ℤ) (m : ℤ) {w : ℤ} (hw : 0 ≤ w) :
    (choose cost m w).good w := by
  rw [choose]
  split
  · exact ⟨hw,le_rfl⟩
  · exact ⟨le_max_left _ _, max_le hw (min_le_right _ _)⟩

def splitAt (V : Ledger (n+1)) (G : Interval) (A : Atom) :=
  choose (fun k => A.dot (V.atKey k)) (A.demand-(G.mul A.nominal).b) A.weight

def assignments {L : Layout} (m : L.Sites → ℤ) (V : Ledger (n+1)) (G : Interval) :=
  fun p => splitAt V G (make L m p)

theorem valid_assignments {L : Layout} (m : L.Sites → ℤ) (V : Ledger (n+1)) (G : Interval) :
    Pay.valid L (assignments (L:=L) m V G) :=
  fun p => choose_ok _ _ (weight_pos L p).le

end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
