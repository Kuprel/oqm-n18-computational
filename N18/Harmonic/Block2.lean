import N18.Harmonic.Span2
import N18.Harmonic.High2_0
import N18.Harmonic.High2_1
import N18.Harmonic.High2_2
import N18.Harmonic.High2_3
import N18.Harmonic.High2_4
import N18.Harmonic.High2_5
import N18.Harmonic.Low2_0
import N18.Harmonic.Low2_1
import N18.Harmonic.Low2_2
import N18.Harmonic.Low2_3
import N18.Harmonic.Low2_4
import N18.Harmonic.Low2_5

namespace N18.Harmonic

def data2 := batch2 levels2_0 levels2_1 levels2_2 levels2_3 levels2_4 levels2_5

theorem block2 : data2.check 150000 160000 = true :=
  span2
    levels2_0 levels2_1 levels2_2 levels2_3 levels2_4 levels2_5
    upper2_0 upper2_1 upper2_2 upper2_3 upper2_4 upper2_5
    lower2_0 lower2_1 lower2_2 lower2_3 lower2_4 lower2_5

#print axioms block2
end N18.Harmonic
