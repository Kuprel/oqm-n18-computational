import N18.Radial.ChartFastCostProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


def Rates.see (R : Rates) : Series.Rates :=
  ⟨R.first.interval,R.slope.interval,R.delta.interval,R.change.interval,R.gap.interval,R.start.interval⟩

def encodeRates (R : Series.Rates) : Rates :=
  ⟨Word.encode R.first,Word.encode R.slope,Word.encode R.delta,
    Word.encode R.change,Word.encode R.gap,Word.encode R.start⟩

@[simp] theorem rates_ok (R : Series.Rates) : (encodeRates R).see = R := by
  simp [Rates.see,encodeRates]

namespace Rates
variable (R : Rates) (A : Anchor) (W : Sizes)

@[simp] theorem val_ok : (R.val A).interval = R.see.val A.see := by
  simp [val,dz,see,Series.Rates.val, Series.Rates.dz,Anchor.see]

theorem atAnchor_ok : (R.atAnchor A W).see = R.see.atAnchor A.see W.see := by
  simp only [atAnchor,Enclosure.see, val_ok, Series.Rates.atAnchor]
  simp [dz,dc,mix,Series.Rates.dz,Series.Rates.dc,Series.Rates.mix,
    Anchor.dz,Anchor.ddz,Series.Anchor.dz,Series.Anchor.ddz,see,Anchor.see]

@[simp] theorem bound_ok : (R.bound A W).see = R.see.bound A.see W.see := by
  rw [bound,atAnchor_ok,wide_ok,Series.Rates.bound]

end Rates
end N18.Radial.Fast
