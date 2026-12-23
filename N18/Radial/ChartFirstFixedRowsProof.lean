import N18.Radial.ChartFirstFixedRows
import N18.Radial.ChartFirstStripPricing

namespace N18.Radial.Fast.FixedRows

open N18.Interpolation.LabelLaw.Ball.Chart

theorem interpolate_eq (a b : ℤ) (n j : ℕ) :
    interpolate a b n j = Fixed.Circle.subdivide a b n j := by
  have hz : (Fixed.Circle.scale:ℚ) ≠ 0 := by norm_num [Fixed.Circle.scale]
  by_cases h : n = 0
  · subst n
    simp [interpolate,Fixed.Circle.subdivide,Fixed.Circle.round,Fixed.Circle.val,hz]
  have q : (1-(j:ℚ)/n)*Fixed.Circle.val a*Fixed.Circle.scale +
      (j:ℚ)/n*Fixed.Circle.val b*Fixed.Circle.scale =
      (↑(((n:ℤ)-j)*a+j*b):ℚ) / n := by
    rw [Fixed.Circle.val,Fixed.Circle.val]
    push_cast
    field_simp
  simp only [interpolate,h,if_false,Fixed.Circle.subdivide,Fixed.Circle.round,add_mul,q,
    Rat.floor_intCast_div_natCast]

theorem levels_eq (a : ℤ) :
    levels a = (Raw.encode (FixedAngle.sc a).1,Raw.encode (FixedAngle.sc a).2) := by
  rfl

theorem area_eq (z l d : Fixed.Interval) (n j : ℕ) :
    area (Raw.encode z) (Raw.encode l) (Raw.encode d) n j =
      Raw.encode (heightFactor z l d n j) := by
  unfold area heightFactor
  split_ifs <;> rfl

def edge (x : EndsAt) : Edge := ⟨x.i,x.j,Raw.encode x.x,inv (Raw.encode x.d)⟩

theorem strip_eq (w : Four EndsAt) (d z : Fixed.Interval) (g : Pair) :
    strip (edge (at4 w g)) (Raw.encode d) (Raw.encode z) g = stripAt w d z g := by
  unfold strip stripAt
  split_ifs <;> rfl

theorem strips_eq (w : Four EndsAt) (d z : Fixed.Interval) :
    save4 (fun g => strip (at4 (save4 fun h => edge (at4 w h)) g) (Raw.encode d) (Raw.encode z) g) =
      save4 (stripAt w d z) := by
  rw [save4_ok]
  exact congrArg save4 (funext (strip_eq w d z))

variable (L : Lattice.Layout)

def data :=
  let V := cache Fixed.Circle.level
  cache fun i : Fin 13 =>
    let w := save4 (knot V i)
    Data.mk (L.rows i) (Lattice.tick i.val) (Lattice.tick (i.val+1))
      (Raw.encode (L.vertical i)) (save4 fun g => edge (at4 w g))

theorem latitude_eq (i : Fin 13) (j : ℕ) :
    latitude ((data L).get i) j = (FixedAngle.heights L).get i j := by
  simp only [latitude,data,cache_ok,FixedAngle.heights,interpolate_eq,levels_eq,area_eq,strips_eq]
  rfl

def board :=
  setup (r:=numRows L) guide (data L) (FixedAngle.direction L)

theorem board_eq : board L = FixedAngle.board L := by
  simp only [board,setup,FixedAngle.board,latitude_eq]

end N18.Radial.Fast.FixedRows
