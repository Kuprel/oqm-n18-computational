import N18.Radial.ChartFastEdgeGroup

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


namespace PackedTicket

def offsets : Array ℕ := #[132,1,3,6,2,264,4,5,12,9,396,66]

def byte (b : ByteArray) (i : ℕ) := (b[i]?.getD 0).toNat

def number (b : ByteArray) (i m : ℕ) :=
  Fin.foldl m (fun z j => 64*z + (byte b (i+m-1-j.val) - 48)) 0

/-- The text supplies proposed prices. All decoded prices are checked by the same test. -/
def parse (b : ByteArray) (n : ℕ) : ℕ × Array ℤ :=
  Fin.foldl n (fun p _ =>
    let i := p.1
    let v := p.2
    let c := byte b i
    if c < 112 then (i+7,v.push (number b i 7))
    else if c = 124 then (i+10,v.push (number b (i+1) 9))
    else
      let d := offsets[c-112]?.getD 0
      let a := v[v.size-d]?.getD (-1)
      (i+1,v.push a))
    (0,#[])

def ticket (n γ : ℕ) (s : String) : Option Ticket :=
  let a := parse s.toUTF8 ((n+1)*132)
  if a.1 != s.utf8ByteSize then none
  else if h : a.2.size = (n+1)*132 then some ⟨n,⟨a.2,h⟩,γ⟩ else none

end PackedTicket
end N18.Radial.Fast
