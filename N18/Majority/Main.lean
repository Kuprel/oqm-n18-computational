import N18.Majority.Steered
import N18.Harmonic.Result

/-!
# From coverage in the majority construction to all higher values of p

The switch to the earlier construction occurs at p = 57/100. The two
constructions share the same statement about exact projective simulation.
-/
namespace N18.Majority

theorem Spans.sufficient {l : ℕ} (h : Spans l 140000) {p : ℝ}
    (hp : 1/2 < p) (hl : Harmonic.prob l ≤ bias p) (hq : p < 1) : OneBit p := by
  rcases le_total (57/100) p with u|u
  · exact fifty_seven_hundredths u hq
  · apply h.oneBit hp hq hl
    norm_num [Harmonic.prob,Harmonic.M,bias]
    linarith

#print axioms Spans.sufficient
end N18.Majority
