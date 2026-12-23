import N18.Radial.ChartMidTillNote
import N18.Radial.ChartMidTillProof

namespace N18.Radial.Fast.Refine.Latitude.Till

open Chunks (Ledger)
variable {n : ℕ}

theorem note_eq (p : Corner) (w m : ℤ) : (note p w m).view = Counter.ticket p.view w m := rfl

theorem first_eq (s : Note) : s.view.base.first = s.w.first := by
  simp only [Note.view,weight]
  split <;> rfl

theorem second_eq (s : Note) : s.view.base.second = s.w.second := by
  simp only [Note.view,weight]
  split <;> rfl

theorem less_eq (P : PriceRows.Table n) (s : Note) (k : Fin n) :
    less P s k = Counter.less P s.view k := by
  simp only [less,Counter.less,first_eq,second_eq]
  rfl

theorem deposit_eq (l : Ledger n) (k : Fin n) (s : Note) :
    deposit l k s = Counter.deposit l k s.view := by
  cases l with
  | plain => rfl
  | grid p =>
    rw [deposit]
    split
    · next h =>
      rw [s.hs] at h
      obtain ⟨d,e⟩ := (Bool.and_eq_true ..).mp h
      have hw := of_decide_eq_true d
      simp only [Counter.deposit,first_eq,second_eq]
      simp only [Note.view,hw,e,↓reduceIte]
    · rfl

end N18.Radial.Fast.Refine.Latitude.Till
