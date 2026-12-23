import N18.Radial.ChartFastTicket

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


def readTicket (n γ : ℕ) (s : String) : Option Ticket :=
  let v := (s.splitOn " ").toArray.map (fun w => w.toInt?.getD (-1))
  if e : v.size = (n+1)*132 then some ⟨n,⟨v,e⟩,γ⟩ else none

def certify (s l q c t : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block)
    (n γ : ℕ) (v : String) : Bool :=
  match readTicket n γ v with
  | none => false
  | some T => atKey s l q c t top T G B

theorem certify_ok (s l q c t : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block)
    (n γ : ℕ) (v : String) (h : certify s l q c t top G B n γ v = true) :
    condition s l q c t top G B := by
  unfold certify at h
  split at h
  · contradiction
  · exact atKey_ok _ _ _ _ _ _ _ _ _ h

end N18.Radial.Fast
