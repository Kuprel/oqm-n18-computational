import N18.Radial.ChartFirstInlandTransitQuote

namespace N18.Radial.TinyNative.Delta.Quick.Transit
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_q)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem band_eq (a b : ℚ) (p q d : ℤ) (x y : ℚ) (hd : 0 < d)
    (hp : (p:ℚ) = x*d) (hq : (q:ℚ) = y*d) :
    let z := min (min (100*d) p) q
    let t := max (max 0 p) q
    let u : ℤ := a.den*b.den
    let v := min (t*u) (z*u + a.num*b.den*(p-z) + b.num*a.den*(q-z))
    ((v:ℤ):ℚ) / ((d*u:ℤ):ℚ) = Envelope.bound [(a,x),(b,y)] := by
  have hp' : (0:ℚ) < d := by exact_mod_cast hd
  have ha := a.den_pos
  have hb := b.den_pos
  have hr : (0:ℚ) < d * ((a.den:ℚ)*b.den) := by positivity
  have hm : max 0 (x*(d:ℚ)) = max 0 x * d := by simpa using max_right 0 x d hp'.le
  dsimp only
  push_cast
  rw [hp,hq,min_right _ _ _ hp'.le,min_right _ _ _ hp'.le,hm,max_right _ _ _ hp'.le]
  change _ = min (max (max 0 x) y)
    (min (min 100 x) y + (a*(x-min (min 100 x) y) + (b*(y-min (min 100 x) y) + 0)))
  rw [div_eq_iff hr.ne',← min_right _ _ _ hr.le,Ticks.num_eq,Ticks.num_eq]
  congr 1 <;> ring

theorem bound_eq (l h f a b : ℚ) (p q d : ℤ) (x y : ℚ) (hd : 0 < d)
    (hp : (p:ℚ) = x*d) (hq : (q:ℚ) = y*d) :
    boundPair l h f a b p q d =
      let v := max (1/1000000000000) (Envelope.bound [(a,x),(b,y)])
      ticket (max 0 l / v) (max 0 ((1-f)*l + f*h) / v) := by
  have ha := a.den_pos
  have hb := b.den_pos
  simp only [boundPair,ticket_eq _ _ l h f (by positivity : 0 < d*((a.den:ℤ)*b.den)),
    band_eq a b p q d x y hd hp hq]

end N18.Radial.TinyNative.Delta.Quick.Transit
