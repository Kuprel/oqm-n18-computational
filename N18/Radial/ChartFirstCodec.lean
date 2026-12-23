import N18.Radial.ChartFirstPredict

namespace N18.Radial.Fast.Refine


namespace Packed

/-- Deltas between successive price sheets are transmitted most significant
digit first in base 32. The upper half of the URL-safe alphabet marks a
continuing digit. A period and one digit copy 1 to 32 adjacent prior entries. -/
def digit (c : Char) :=
  let k := c.toNat
  if 48 ≤ k ∧ k ≤ 57 then k-48
  else if 65 ≤ k ∧ k ≤ 90 then k-55
  else if 97 ≤ k ∧ k ≤ 122 then k-61
  else if k = 45 then 62
  else if k = 95 then 63
  else 64

def extend (v : Array Int) (d : Int) :=
  let prev := if 132 ≤ v.size then v[v.size-132]?.getD 0 else 0
  v.push (prev+d)

structure State where
  data : Array Int
  acc : Nat
  run : Bool

def step : Option State → Char → Option State
  | none,_ => none
  | some s,c =>
    let d := digit c
    if s.run then
      if d < 32 then
        let v := (List.range (d+1)).foldl (fun u _ => extend u 0) s.data
        some ⟨v,0,false⟩
      else none
    else if d < 32 then some ⟨extend s.data (s.acc*32+d:Nat),0,false⟩
    else if d < 64 then some ⟨s.data,s.acc*32+d-32,false⟩
    else if c == '.' && s.acc == 0 then some ⟨s.data,0,true⟩
    else none

def read (n : Nat) (str : String) : Option (Sheet (n+1)) := do
  let s ← str.foldl step (some ⟨#[],0,false⟩)
  if s.acc != 0 || s.run then none
  else if e : s.data.size = (n+1)*132 then some ⟨s.data,e⟩
  else none

end Packed

end N18.Radial.Fast.Refine
