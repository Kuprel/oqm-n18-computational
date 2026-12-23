import N18.Radial.ChartMidMeridianBasisRatio

namespace N18.Radial.TinyNative.Delta.Meridian.Basis
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos radix_q)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem height_round (v : ℚ) (l s n : ℤ) (hn : 0 < n) :
    max 0 (upDiv (v.num*l*s) ((v.den:ℤ)*4*radix*radix*n)) =
      max 0 (Quick.up (max 0 (v*((l:ℚ)/radix)*((s:ℚ)/(4*radix*radix))) * (1/(n:ℚ)))) := by
  have hr := radix_pos
  have hv := v.den_pos
  rw [clamp_up _ _ (by positivity)]
  apply congrArg (max (0:ℤ))
  apply ceil_eq _ _ (by positivity)
  push_cast
  conv_lhs => rw [← Rat.num_div_den v]
  field_simp

theorem full_round (v : ℚ) (l m : ℤ) (hm : 0 ≤ m) :
    max 0 (upDiv (v.num*l*m) ((v.den:ℤ)*radix)) =
      max 0 (Quick.up (max 0 (v*((l:ℚ)/radix)) * rat m)) := by
  have hr := radix_pos
  have hv := v.den_pos
  rw [rat_eq,clamp_up _ _ (by positivity)]
  apply congrArg (max (0:ℤ))
  apply ceil_eq _ _ (by positivity)
  push_cast
  conv_lhs => rw [← Rat.num_div_den v]
  field_simp

def values (a : Row ℤ) := Vector.ofFn fun j => rat (a.get j)

def panel (cs : List (Key × ℚ)) (t z : Word) (c : Shifted.Charge)
    (u : ℚ) (n : ℤ) (m : Row ℤ) : MeanPanel :=
  ⟨⟨⟨⟨cs,⟨rat t.a,rat t.b⟩,Vector.replicate 3 0⟩,z⟩,u,1/(n:ℚ),c⟩,values m⟩

theorem row_eq (cs : List (Key × ℚ)) (t z : Word) (c : Shifted.Charge)
    (u : ℚ) (n : ℤ) (m : Row ℤ) (hn : 0 < n) (hm : ∀ j, 0 ≤ m.get j) (k : Key) (b : Bool) :
    row (Envelope.height cs k) (side z b) n (Vector.ofFn (shape t.a t.b)) m =
      Meter.row (panel cs t z c u n m) k b := by
  simp only [row,get_ofFn,height_round _ _ _ n hn,full_round _ _ _ (hm _),
    Meter.row,Meter.charge,Shifted.height,Shifted.mean,Shifted.radial,
    panel,side_eq,shape_eq,values]

theorem fill_eq (cs : List (Key × ℚ)) (t z : Word) (c : Shifted.Charge)
    (u : ℚ) (n : ℤ) (m : Row ℤ) (hn : 0 < n) (hm : ∀ j, 0 ≤ m.get j) :
    fill cs t z (Table.fee c u) n m = Meter.fill (panel cs t z c u n m) := by
  have he (i : Key × ℚ) : entry cs (side z true) (side z false) n
      (Vector.ofFn (shape t.a t.b)) m i = Meter.datum (panel cs t z c u n m) i.1 := by
    rw [entry,Meter.datum,row_eq cs t z c u n m hn hm,row_eq cs t z c u n m hn hm]
  have ht (x : ℤ) : Quick.down (rat x) = x := by rw [← Outline.scaled_eq,scaled_rat]
  simp only [fill,Meter.fill,funext he,panel,Table.fee,Meter.fee,Meter.rate,Outline.scaled_eq,
    Quick.up,ht]

end N18.Radial.TinyNative.Delta.Meridian.Basis
