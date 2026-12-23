import N18.Harmonic.Span0
import N18.Harmonic.High0_0
import N18.Harmonic.High0_1
import N18.Harmonic.High0_2
import N18.Harmonic.High0_3
import N18.Harmonic.High0_4
import N18.Harmonic.High0_5
import N18.Harmonic.Low0_0
import N18.Harmonic.Low0_1
import N18.Harmonic.Low0_2
import N18.Harmonic.Low0_3
import N18.Harmonic.Low0_4
import N18.Harmonic.Low0_5

namespace N18.Harmonic

def data0 := batch0 levels0_0 levels0_1 levels0_2 levels0_3 levels0_4 levels0_5

theorem block0 : data0.check 140000 145000 = true :=
  span0
    levels0_0 levels0_1 levels0_2 levels0_3 levels0_4 levels0_5
    upper0_0 upper0_1 upper0_2 upper0_3 upper0_4 upper0_5
    lower0_0 lower0_1 lower0_2 lower0_3 lower0_4 lower0_5

#print axioms block0
end N18.Harmonic
