import N18.Radial.ChartMidOutline
import N18.Radial.ChartMidStockProof

namespace N18.Radial.TinyNative.Delta.Quick.Outline
open N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (stash_eq)

theorem height_eq (a b z : ℚ) : (ramp a b).height z = rise a b z := by
  change (if a < b then (if z ≤ a then 0 else if b ≤ z then 1 else
    (z-a)*(1/(b-a))) else rise a b z) = _
  split
  · next h =>
    rw [rise,if_neg h.ne]
    split
    · next f =>
      rw [max_eq_right (sub_nonpos.mpr f),max_eq_right (sub_nonpos.mpr (f.trans h.le))]
      simp
    · next f =>
      rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge f))]
      split
      · next g =>
        rw [max_eq_left (sub_nonneg.mpr g),show z-a-(z-b) = b-a by ring]
        exact (div_self (sub_ne_zero.mpr h.ne')).symm
      · next g =>
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge g)),sub_zero]
        ring
  · rfl

theorem cap_eq (D : Key → Node) (s b : Bool) (i : Key) (l u : ℚ)
    (h : (s,b) = ((D i).s,(D i).b)) :
    (hat D i).cap l u = crest D s b l u i := by
  simp only [Hat.cap,hat,height_eq,crest,Cap.crest,h,true_and,↓reduceIte]
  rfl

theorem line_eq (D : Key → Node) (s b : Bool) :
    line (family D) s b = classes D s b (List.finRange 22) := by
  cases s <;> cases b <;> rfl

theorem sample_eq (D : Key → Node) (s b : Bool) (ks : List Key) (l u : ℚ) :
    sample (classes D s b ks) l u =
      (ks.filter fun i => decide (0 < crest D s b l u i)).map (fun i => (i,crest D s b l u i)) := by
  unfold classes sample
  induction ks with
  | nil => rfl
  | cons i is ih =>
    simp at ih
    by_cases h : (s,b) = ((D i).s,(D i).b)
    · have m : fits D s b i = true := decide_eq_true h
      have z : (hat D i).id = i := rfl
      by_cases g : 0 < crest D s b l u i <;>
        simp [m,cap_eq D s b i l u h,z,g,ih]
    · have m : fits D s b i = false := decide_eq_false h
      have z : crest D s b l u i = 0 := by simp [crest,h]
      simp [m,z,ih]

theorem mask_eq (D : Key → Node) (g : Base) (b : BandData) (l u : ℚ) (P : Position) :
    mask (family D) g b l u P = P.mask D g b l u := by
  simp only [mask,line_eq,sample_eq,Position.mask,stash_eq,make,collect,Position.roof]
  rfl

end N18.Radial.TinyNative.Delta.Quick.Outline
