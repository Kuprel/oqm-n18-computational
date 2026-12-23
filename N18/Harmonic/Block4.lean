import N18.Harmonic.Span4
import N18.Harmonic.High4_0
import N18.Harmonic.High4_1
import N18.Harmonic.High4_2
import N18.Harmonic.High4_3
import N18.Harmonic.High4_4
import N18.Harmonic.Low4_0
import N18.Harmonic.Low4_1
import N18.Harmonic.Low4_2
import N18.Harmonic.Low4_3
import N18.Harmonic.Low4_4

namespace N18.Harmonic

def data4 := batch4 levels4_0 levels4_1 levels4_2 levels4_3 levels4_4

theorem block4 : data4.check 165000 170000 = true :=
  span4
    levels4_0 levels4_1 levels4_2 levels4_3 levels4_4
    upper4_0 upper4_1 upper4_2 upper4_3 upper4_4
    lower4_0 lower4_1 lower4_2 lower4_3 lower4_4

#print axioms block4
end N18.Harmonic
