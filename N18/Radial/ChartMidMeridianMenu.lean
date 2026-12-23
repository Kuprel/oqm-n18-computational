import N18.Radial.ChartMidMeridianParkScout

namespace N18.Interpolation.LabelLaw.Ball
namespace Chart.First.Inland.ParkPack
open N18.Radial Tiny.Focus Tiny.Focus.Ledger

@[noinline] def recache (q : FareRow) : FareRow :=
  let u := TinyNative.tabulate (q.fees true)
  let v := TinyNative.tabulate (q.fees false)
  {q with fees := fun b i => (if b then u else v).get i}

theorem recache_eq (q : FareRow) : recache q = q := by
  rcases q with ⟨l,r,f⟩
  unfold recache
  apply congrArg (FareRow.mk l r)
  funext b i
  cases b <;> exact Tiny.Pole.Native.get_eq _ _

@[noinline] def shelf (rows : List FareRow) := rows.map recache

theorem shelf_ok {rows : List FareRow} (h : ∀ q ∈ rows, FareRow.valid q) :
    ∀ q ∈ shelf rows, FareRow.valid q := by
  intro q hq
  obtain ⟨v,hv,e⟩ := List.mem_map.mp hq
  rw [recache_eq] at e
  subst q
  exact h v hv

end Chart.First.Inland.ParkPack
end N18.Interpolation.LabelLaw.Ball
