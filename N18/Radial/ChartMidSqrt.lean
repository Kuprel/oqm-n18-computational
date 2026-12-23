import N18.Radial.ChartMidTrunkField

namespace N18.Radial.Fast.ShortProduct.Square

@[inline] def square (k : UInt64) : UInt64 :=
  quotient k k + (k*k % 2199023255552 + 2199023255551) / 2199023255552

@[inline] def accepted (x k : UInt64) :=
  decide (k < 140737488355327) && decide (square k ≤ x) && decide (x < square (k+1))

@[inline] def estimate (x : UInt64) :=
  (x.toFloat * (2199023255552:UInt64).toFloat).sqrt.toUInt64

/-- Keep the two square-root proposals and all four exact comparisons in
    machine words. The fallback covers negative, large and ambiguous inputs. -/
def normalized (v : @& Word) : Word :=
  let fallback := fun _ : Unit =>
    Word.pack (Radical.checked (max 0 v.a)) (Radical.checked v.b + 1)
  if v.raw.isNone && decide ((0:UInt64).toInt64 ≤ v.lo) && decide ((0:UInt64).toInt64 ≤ v.hi) then
    let l := v.lo.toUInt64
    let h := v.hi.toUInt64
    let a := estimate l
    let b := estimate h
    if accepted l a && accepted h b then
      ⟨a.toInt64,(b+1).toInt64,none⟩
    else fallback ()
  else fallback ()

def normal (x : @& Word) : Word :=
  (normalized (Word.one.subB (Bolt.mul x x))).clamp

end N18.Radial.Fast.ShortProduct.Square
