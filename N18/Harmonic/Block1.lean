import N18.Harmonic.Span1
import N18.Harmonic.High1_0
import N18.Harmonic.High1_1
import N18.Harmonic.High1_2
import N18.Harmonic.High1_3
import N18.Harmonic.High1_4
import N18.Harmonic.Low1_0
import N18.Harmonic.Low1_1
import N18.Harmonic.Low1_2
import N18.Harmonic.Low1_3
import N18.Harmonic.Low1_4

namespace N18.Harmonic

def data1 := batch1 levels1_0 levels1_1 levels1_2 levels1_3 levels1_4

theorem block1 : data1.check 145000 150000 = true :=
  span1
    levels1_0 levels1_1 levels1_2 levels1_3 levels1_4
    upper1_0 upper1_1 upper1_2 upper1_3 upper1_4
    lower1_0 lower1_1 lower1_2 lower1_3 lower1_4

#print axioms block1
end N18.Harmonic
